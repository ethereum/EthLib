module

public import EthLib.Execution.Proofs.Evm.Instructions.AccountData
public import EthLib.Execution.Proofs.Evm.Instructions.Storage
public import EthLib.Execution.Proofs.Evm.FrameAgreement
public import EthLib.Execution.Proofs.Evm.Reads
public import EthLib.Execution.Proofs.State.Agreement
public import EthLib.Base.Proofs.Except
public import EthLib.Base.Proofs.MapM

/-!
# Proofs: changing state outside an instruction's read

Take two frames whose states agree on some sets.

An instruction gives the same failure on both, unless the failure aborts the run.

On success, it gives agreeing frames, when the sets hold every read of the result.

The file covers every instruction of the dispatch.

The calls and the creations are outside the dispatch.

These are local steps toward the coverage of [EIP-7928, Scope and Inclusion][bal].

The warm access sets determine the charges in [EIP-2929, Storage read changes][warm].

[bal]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7928.md#scope-and-inclusion
[warm]: https://eips.ethereum.org/EIPS/eip-2929#storage-read-changes
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Bytes32 Hash32 U256 toAddressMasked)
open EthLib.Execution.State (EMPTY_CODE_HASH)
open EthLib.Execution.State.TransactionState (AgreesOn)

variable {fork : Base.Fork} {Meter : Type} [GasMeter Meter]

/-- Changing the state keeps BALANCE's result when the balance it reads agrees.

On success, the other state receives exactly the account read. -/
theorem balanceStep_congr_state {evm : Evm fork Meter} {word : U256} {rest : List U256}
    (stack : evm.stack.val = word :: rest) (other : State.TransactionState)
    (read : (other.getAccount (toAddressMasked word)).balance =
      (evm.state.getAccount (toAddressMasked word)).balance) :
    balanceStep { evm with state := other } =
      (balanceStep evm).map (fun after =>
        { after with state := other.recordAccountRead (toAddressMasked word) }) := by
  rw [balanceStep_cons (evm := { evm with state := other }) stack, balanceStep_cons stack]
  by_cases berlin : fork ≥ .berlin <;>
    simp only [accessAddress, berlin, ↓reduceIte, Except.map] <;>
    split <;> simp_all

/-- Changing the state keeps SLOAD's result when the word it reads agrees.

On success, the other state receives exactly the storage read. -/
theorem sloadStep_congr_state {evm : Evm fork Meter} {word : U256} {rest : List U256}
    (stack : evm.stack.val = word :: rest) (other : State.TransactionState)
    (read : other.getStorage evm.message.currentTarget (U256.toBeBytes word) =
      evm.state.getStorage evm.message.currentTarget (U256.toBeBytes word)) :
    sloadStep { evm with state := other } =
      (sloadStep evm).map (fun after =>
        { after with
          state := other.recordStorageRead evm.message.currentTarget (U256.toBeBytes word) }) := by
  rw [sloadStep_cons (evm := { evm with state := other }) stack, sloadStep_cons stack]
  by_cases berlin : fork ≥ .berlin <;>
    simp only [accessStorageKey, berlin, ↓reduceIte, Except.map] <;>
    split <;> simp_all

/-- Changing the state keeps EXTCODEHASH's result when the account it reads agrees.

On success, the other state receives exactly the account read. -/
theorem extcodehashStep_congr_state {evm : Evm fork Meter} {word : U256} {rest : List U256}
    (stack : evm.stack.val = word :: rest) (other : State.TransactionState)
    -- The whole account must agree, since the empty account gives zero.
    (read : other.getAccount (toAddressMasked word) =
      evm.state.getAccount (toAddressMasked word)) :
    extcodehashStep { evm with state := other } =
      (extcodehashStep evm).map (fun after =>
        { after with state := other.recordAccountRead (toAddressMasked word) }) := by
  rw [extcodehashStep_cons (evm := { evm with state := other }) stack, extcodehashStep_cons stack]
  by_cases berlin : fork ≥ .berlin <;>
    simp only [accessAddress, berlin, ↓reduceIte, Except.map] <;>
    split <;> simp_all

/-! ## Frames whose states agree -/

/-- Two frames that differ only in their states, which agree on three sets.

The sets name addresses, slots and code hashes, as for two transaction states. -/
structure FrameAgrees (account : Address → Prop) (slot : Address → Bytes32 → Prop)
    (code : Hash32 → Prop) (a b : Evm fork Meter) : Prop where
  /-- Apart from the state, the two frames are equal.

  Their stack, gas meter and substate, including the warm access sets, are the same. -/
  rest : b = { a with state := b.state }
  /-- The two states agree on the three sets. -/
  state : AgreesOn account slot code a.state b.state

/-- Every read that a state records is in the sets.

Each account read is in the first set, and each storage read is in the second. -/
structure ReadsIn (account : Address → Prop) (slot : Address → Bytes32 → Prop)
    (tx : State.TransactionState) : Prop where
  /-- Each account that the state read. -/
  account : ∀ address, address ∈ tx.accountReads → account address
  /-- Each storage key that the state read, with its address. -/
  slot : ∀ address key, key ∈ tx.storageReads.getD address ∅ → slot address key

/-- The code hash of each account in the first set is empty, written, or in the second set. -/
def CodesIn (account : Address → Prop) (code : Hash32 → Prop)
    (tx : State.TransactionState) : Prop :=
  ∀ address, account address →
    (tx.getAccount address).codeHash = EMPTY_CODE_HASH ∨
      (tx.getAccount address).codeHash ∈ tx.codeWrites ∨ code (tx.getAccount address).codeHash

/-! ## Steps that never touch the state -/

/-- A step that neither reads nor writes the state.

Replacing the state before the step replaces it after the step. -/
private def StateFree (run : Evm fork Meter → Except EvmError (Evm fork Meter)) : Prop :=
  ∀ evm other, run { evm with state := other } =
    (fun after => { after with state := other }) <$> run evm

omit [GasMeter Meter] in
/-- A pop moves a replaced state through unchanged. -/
theorem popWord_withState (evm : Evm fork Meter) (other : State.TransactionState) :
    popWord { evm with state := other } =
      (fun p => (p.1, { p.2 with state := other })) <$> popWord evm := by
  simp only [popWord]
  cases evm.stack.pop <;> rfl

omit [GasMeter Meter] in
/-- A push moves a replaced state through unchanged. -/
theorem pushWord_withState (evm : Evm fork Meter) (other : State.TransactionState)
    (x : U256) :
    pushWord { evm with state := other } x =
      (fun after => { after with state := other }) <$> pushWord evm x := by
  simp only [pushWord]
  cases evm.stack.push x <;> rfl

/-- A charge moves a replaced state through unchanged. -/
theorem chargeGas_withState (evm : Evm fork Meter) (other : State.TransactionState)
    (amount : Nat) :
    chargeGas { evm with state := other } amount =
      (fun after => { after with state := other }) <$> chargeGas evm amount := by
  simp only [chargeGas]
  cases GasMeter.charge evm.gas amount <;> rfl

/-- A charge with memory moves a replaced state through unchanged. -/
theorem chargeGasAndMemory_withState (evm : Evm fork Meter)
    (other : State.TransactionState) (cost : Nat) (ranges : List (U256 × U256)) :
    chargeGasAndMemory { evm with state := other } cost ranges =
      (fun after => { after with state := other }) <$> chargeGasAndMemory evm cost ranges := by
  simp only [chargeGasAndMemory, chargeGas_withState, bind_map_left, map_bind, map_pure]

omit [GasMeter Meter] in
private theorem popTopics_withState (evm : Evm fork Meter) (other : State.TransactionState)
    (n : Nat) :
    popTopics { evm with state := other } n =
      (fun p => (p.1, { p.2 with state := other })) <$> popTopics evm n := by
  induction n generalizing evm with
  | zero => rfl
  | succ k ih =>
    simp only [popTopics, popWord_withState, bind_map_left, map_bind, map_pure, ih]

/-- Unfold a step and move the replaced state through each of its parts. -/
local macro "state_free" : tactic =>
  `(tactic| (simp only [popWord_withState, pushWord_withState, chargeGas_withState,
               chargeGasAndMemory_withState, popTopics_withState, bind_map_left, map_bind,
               map_pure, advance, bind_assoc, pure_bind]
             repeat' (first
               | rfl
               | refine congrArg (fun k => _ >>= k) (funext fun _ => ?_)
               | (split <;> simp_all [map_pure, throw, throwThe, MonadExceptOf.throw]))))

private theorem unaryOp_stateFree (cost : Nat) (f : U256 → U256) :
    StateFree (unaryOp (fork := fork) (Meter := Meter) cost f) := by
  intro evm other
  simp only [unaryOp]
  state_free

private theorem binaryOp_stateFree (cost : Nat) (f : U256 → U256 → U256) :
    StateFree (binaryOp (fork := fork) (Meter := Meter) cost f) := by
  intro evm other
  simp only [binaryOp]
  state_free

private theorem ternaryOp_stateFree (cost : Nat) (f : U256 → U256 → U256 → U256) :
    StateFree (ternaryOp (fork := fork) (Meter := Meter) cost f) := by
  intro evm other
  simp only [ternaryOp]
  state_free

private theorem readFrame_stateFree (cost : Nat) (value : Evm fork Meter → U256)
    (hvalue : ∀ evm other, value { evm with state := other } = value evm) :
    StateFree (readFrame cost value) := by
  intro evm other
  simp only [readFrame]
  state_free
  simp only [hvalue]

private theorem readNumber_stateFree (cost : Nat) (value : Evm fork Meter → Nat)
    (hvalue : ∀ evm other, value { evm with state := other } = value evm) :
    StateFree (readNumber cost value) := by
  intro evm other
  simp only [readNumber, hvalue]
  split
  · exact readFrame_stateFree cost _ (fun _ _ => rfl) evm other
  · state_free

private theorem expStep_stateFree : StateFree (expStep (Meter := Meter) fork) := by
  intro evm other
  simp only [expStep]
  state_free

private theorem keccak256Step_stateFree :
    StateFree (keccak256Step (fork := fork) (Meter := Meter)) := by
  intro evm other
  simp only [keccak256Step]
  state_free

private theorem popStep_stateFree : StateFree (popStep (fork := fork) (Meter := Meter)) := by
  intro evm other
  simp only [popStep]
  state_free

private theorem pushN_stateFree (n : Fin 33) :
    StateFree (pushN (fork := fork) (Meter := Meter) n) := by
  intro evm other
  simp only [pushN]
  state_free

private theorem dupN_stateFree (n : Fin 16) :
    StateFree (dupN (fork := fork) (Meter := Meter) n) := by
  intro evm other
  simp only [dupN]
  state_free

private theorem swapN_stateFree (n : Fin 16) :
    StateFree (swapN (fork := fork) (Meter := Meter) n) := by
  intro evm other
  simp only [swapN]
  state_free
  rename_i a
  rcases a with ⟨_, ⟨_ | ⟨top, rest⟩, h⟩⟩
  · rfl
  · dsimp only
    cases rest[n.val]? <;> rfl

private theorem dupnStep_stateFree : StateFree (dupnStep (fork := fork) (Meter := Meter)) := by
  intro evm other
  simp only [dupnStep]
  state_free

private theorem swapnStep_stateFree : StateFree (swapnStep (fork := fork) (Meter := Meter)) := by
  intro evm other
  simp only [swapnStep]
  state_free
  rename_i a
  cases decodeSingle (immediateByte a.code a.pc) with
  | none => rfl
  | some k =>
    dsimp only
    cases exchangeItems a.stack 0 k <;> rfl

private theorem exchangeStep_stateFree :
    StateFree (exchangeStep (fork := fork) (Meter := Meter)) := by
  intro evm other
  simp only [exchangeStep]
  state_free
  rename_i a
  cases decodePair (immediateByte a.code a.pc) with
  | none => rfl
  | some k =>
    dsimp only
    cases exchangeItems a.stack k.1 k.2 <;> rfl

omit [GasMeter Meter] in
private theorem stopStep_stateFree : StateFree (stopStep (fork := fork) (Meter := Meter)) := by
  intro evm other
  simp only [stopStep]
  state_free

private theorem jumpStep_stateFree : StateFree (jumpStep (fork := fork) (Meter := Meter)) := by
  intro evm other
  simp only [jumpStep]
  state_free

private theorem jumpiStep_stateFree : StateFree (jumpiStep (fork := fork) (Meter := Meter)) := by
  intro evm other
  simp only [jumpiStep]
  state_free

private theorem jumpdestStep_stateFree :
    StateFree (jumpdestStep (fork := fork) (Meter := Meter)) := by
  intro evm other
  simp only [jumpdestStep]
  state_free

private theorem mloadStep_stateFree : StateFree (mloadStep (fork := fork) (Meter := Meter)) := by
  intro evm other
  simp only [mloadStep]
  state_free

private theorem mstoreStep_stateFree : StateFree (mstoreStep (fork := fork) (Meter := Meter)) := by
  intro evm other
  simp only [mstoreStep]
  state_free

private theorem mstore8Step_stateFree :
    StateFree (mstore8Step (fork := fork) (Meter := Meter)) := by
  intro evm other
  simp only [mstore8Step]
  state_free

private theorem mcopyStep_stateFree : StateFree (mcopyStep (fork := fork) (Meter := Meter)) := by
  intro evm other
  simp only [mcopyStep]
  state_free

private theorem calldataloadStep_stateFree :
    StateFree (calldataloadStep (fork := fork) (Meter := Meter)) := by
  intro evm other
  simp only [calldataloadStep]
  state_free

private theorem copyToMemory_stateFree (base : Nat) (source : Evm fork Meter → ByteArray)
    (hsource : ∀ evm other, source { evm with state := other } = source evm) :
    StateFree (fun evm => copyToMemory base (source evm) evm) := by
  intro evm other
  simp only [copyToMemory, hsource]
  state_free

private theorem returndatacopyStep_stateFree :
    StateFree (returndatacopyStep (fork := fork) (Meter := Meter)) := by
  intro evm other
  simp only [returndatacopyStep]
  state_free

private theorem returnStep_stateFree : StateFree (returnStep (fork := fork) (Meter := Meter)) := by
  intro evm other
  simp only [returnStep, haltWithOutput]
  state_free

private theorem revertStep_stateFree : StateFree (revertStep (fork := fork) (Meter := Meter)) := by
  intro evm other
  simp only [revertStep, haltWithOutput]
  state_free

private theorem blockhashStep_stateFree :
    StateFree (blockhashStep (fork := fork) (Meter := Meter)) := by
  intro evm other
  simp only [blockhashStep]
  state_free

private theorem blobhashStep_stateFree (h : .dencun ≤ fork) :
    StateFree (blobhashStep (Meter := Meter) h) := by
  intro evm other
  simp only [blobhashStep]
  state_free

private theorem logStep_stateFree (n : Nat) :
    StateFree (logStep (fork := fork) (Meter := Meter) n) := by
  intro evm other
  simp only [logStep]
  state_free

private theorem stackOnlyStep_stateFree {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hstep : stackOnlyStep fork op = some run) : StateFree run := by
  cases op <;> simp only [stackOnlyStep, Option.some.injEq, reduceCtorEq] at hstep
  all_goals (try split at hstep) <;> (try simp only [Option.some.injEq, reduceCtorEq] at hstep) <;>
    (try subst hstep)
  all_goals first
    | cases hstep
    | with_reducible exact unaryOp_stateFree _ _
    | with_reducible exact binaryOp_stateFree _ _
    | with_reducible exact ternaryOp_stateFree _ _
    | with_reducible exact expStep_stateFree
    | with_reducible exact keccak256Step_stateFree
    | with_reducible exact popStep_stateFree
    | with_reducible exact pushN_stateFree _
    | with_reducible exact dupN_stateFree _
    | with_reducible exact swapN_stateFree _
    | with_reducible exact dupnStep_stateFree
    | with_reducible exact swapnStep_stateFree
    | with_reducible exact exchangeStep_stateFree

private theorem controlFlowStep_stateFree {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hstep : controlFlowStep op = some run) : StateFree run := by
  cases op <;> simp only [controlFlowStep, Option.some.injEq, reduceCtorEq] at hstep <;>
    subst hstep
  · exact stopStep_stateFree
  · exact jumpStep_stateFree
  · exact jumpiStep_stateFree
  · exact readFrame_stateFree _ _ fun _ _ => rfl
  · exact readFrame_stateFree _ _ fun _ _ => rfl
  · exact jumpdestStep_stateFree

private theorem memoryDataStep_stateFree {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hstep : memoryDataStep op = some run) : StateFree run := by
  cases op <;> simp only [memoryDataStep, Option.some.injEq, reduceCtorEq] at hstep <;>
    subst hstep
  all_goals first
    | with_reducible exact mloadStep_stateFree
    | with_reducible exact mstoreStep_stateFree
    | with_reducible exact mstore8Step_stateFree
    | with_reducible exact mcopyStep_stateFree
    | with_reducible exact calldataloadStep_stateFree
    | with_reducible exact returndatacopyStep_stateFree
    | with_reducible exact readFrame_stateFree _ _ fun _ _ => rfl
    | with_reducible exact copyToMemory_stateFree _ (fun evm => evm.message.data) fun _ _ => rfl
    | with_reducible exact copyToMemory_stateFree _ (fun evm => evm.code) fun _ _ => rfl

private theorem returnOpStep_stateFree {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hstep : returnOpStep fork op = some run) : StateFree run := by
  cases op <;> simp only [returnOpStep, Option.some.injEq, reduceCtorEq] at hstep
  · subst hstep
    exact returnStep_stateFree
  · split at hstep
    · cases hstep
      exact revertStep_stateFree
    · cases hstep

private theorem environmentStep_stateFree {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hstep : environmentStep fork op = some run) : StateFree run := by
  cases op <;> simp only [environmentStep, Option.some.injEq, reduceCtorEq] at hstep
  all_goals (try split at hstep) <;> (try simp only [Option.some.injEq, reduceCtorEq] at hstep) <;>
    (try subst hstep)
  all_goals first
    | cases hstep
    | with_reducible exact blockhashStep_stateFree
    | with_reducible exact blobhashStep_stateFree _
    | with_reducible exact readFrame_stateFree _ _ fun _ _ => rfl
    | with_reducible exact readNumber_stateFree _ _ fun _ _ => rfl

private theorem logOpStep_stateFree {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hstep : logOpStep op = some run) : StateFree run := by
  cases op <;> simp only [logOpStep, Option.some.injEq, reduceCtorEq] at hstep
  subst hstep
  exact logStep_stateFree _

/-! ## Steps that keep agreeing frames -/

/-- From agreeing frames, a step fails alike or gives agreeing frames.

The code of the first set and the current account must agree.

A failure that does not abort the run is the same in both frames.

A success with its reads in the sets gives agreeing frames. -/
private def KeepsAgreement (account : Address → Prop) (slot : Address → Bytes32 → Prop)
    (code : Hash32 → Prop) (run : Evm fork Meter → Except EvmError (Evm fork Meter)) : Prop :=
  ∀ e1 e2, FrameAgrees account slot code e1 e2 → CodesIn account code e1.state →
    account e1.message.currentTarget →
    (∀ err, run e1 = .error err → err.aborts = false → run e2 = .error err) ∧
      ∀ a1, run e1 = .ok a1 → ReadsIn account slot a1.state →
        ∃ a2, run e2 = .ok a2 ∧ FrameAgrees account slot code a1 a2

omit [GasMeter Meter] in
/-- A step that keeps agreeing frames keeps them under the conditions of a frame transaction. -/
private theorem KeepsAgreement.inFrame {account : Address → Prop}
    {slot : Address → Bytes32 → Prop} {code : Hash32 → Prop}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (h : KeepsAgreement account slot code run) :
    ∀ e1 e2, FrameReadsIn account slot e1.message.txEnv →
      (AssertFrame e1.message.txEnv → .hegota ≤ fork → WritesIn account slot e1.state) →
      FrameAgrees account slot code e1 e2 → CodesIn account code e1.state →
      account e1.message.currentTarget →
      (∀ err, run e1 = .error err → err.aborts = false → run e2 = .error err) ∧
        ∀ a1, run e1 = .ok a1 → ReadsIn account slot a1.state →
          ∃ a2, run e2 = .ok a2 ∧ FrameAgrees account slot code a1 a2 :=
  fun e1 e2 _ _ => h e1 e2

omit [GasMeter Meter] in
private theorem keepsAgreement_of_stateFree {account : Address → Prop}
    {slot : Address → Bytes32 → Prop} {code : Hash32 → Prop}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)} (hfree : StateFree run)
    (hstate : ∀ {evm after}, run evm = .ok after → after.state = evm.state) :
    KeepsAgreement account slot code run := by
  intro e1 e2 hrel _ _
  obtain ⟨s, rfl⟩ : ∃ s, e2 = { e1 with state := s } := ⟨_, hrel.rest⟩
  rw [hfree e1 s]
  refine ⟨fun err h _ => by rw [h]; rfl, fun a1 h _ => ⟨_, by rw [h]; rfl, rfl, ?_⟩⟩
  rw [hstate h]
  exact hrel.state

omit [GasMeter Meter] in
private theorem popWord_of_nil {evm : Evm fork Meter} (h : evm.stack.val = []) :
    popWord evm = .error .stackUnderflow := by
  have hstack : evm.stack = ⟨[], h ▸ evm.stack.property⟩ := Subtype.ext h
  simp [popWord, hstack, Stack.pop, bind, Except.bind]

variable {account : Address → Prop} {slot : Address → Bytes32 → Prop}
  {code : Hash32 → Prop}

private theorem balanceStep_keeps :
    KeepsAgreement account slot code (balanceStep (fork := fork) (Meter := Meter)) := by
  intro e1 e2 hrel _ _
  obtain ⟨s, rfl⟩ : ∃ s, e2 = { e1 with state := s } := ⟨_, hrel.rest⟩
  rcases hs : e1.stack.val with _ | ⟨word, rest⟩
  · simp only [balanceStep, popWord_of_nil hs, popWord_of_nil (evm := { e1 with state := s }) hs]
    exact ⟨fun _ h _ => h, fun _ h => by cases h⟩
  refine ⟨fun err h _ => ?_, fun a1 h reads => ?_⟩
  · rw [balanceStep_cons hs] at h
    rw [balanceStep_cons (evm := { e1 with state := s }) hs]
    by_cases berlin : fork ≥ .berlin <;>
      simp only [accessAddress, berlin, ↓reduceIte, Except.map] at h ⊢ <;> split at h <;> simp_all
  · have hacc := reads.account _ (mem_accountReads_balanceStep hs h)
    have hread := hrel.state.getAccount_eq (.inr hacc)
    have self := balanceStep_congr_state hs e1.state rfl
    rw [h] at self
    have hst : a1.state = e1.state.recordAccountRead (toAddressMasked word) :=
      congrArg Evm.state (Except.ok.inj self)
    rw [balanceStep_congr_state hs s (by rw [hread]), h]
    refine ⟨_, rfl, rfl, ?_⟩
    rw [hst]
    exact hrel.state.recordAccountRead _

private theorem extcodehashStep_keeps :
    KeepsAgreement account slot code
      (extcodehashStep (fork := fork) (Meter := Meter)) := by
  intro e1 e2 hrel _ _
  obtain ⟨s, rfl⟩ : ∃ s, e2 = { e1 with state := s } := ⟨_, hrel.rest⟩
  rcases hs : e1.stack.val with _ | ⟨word, rest⟩
  · simp only [extcodehashStep, popWord_of_nil hs,
      popWord_of_nil (evm := { e1 with state := s }) hs]
    exact ⟨fun _ h _ => h, fun _ h => by cases h⟩
  refine ⟨fun err h _ => ?_, fun a1 h reads => ?_⟩
  · rw [extcodehashStep_cons hs] at h
    rw [extcodehashStep_cons (evm := { e1 with state := s }) hs]
    by_cases berlin : fork ≥ .berlin <;>
      simp only [accessAddress, berlin, ↓reduceIte, Except.map] at h ⊢ <;> split at h <;> simp_all
  · have hacc := reads.account _ (by
      rw [(reads_extcodehashStep hs h).1]
      exact Std.ExtTreeSet.mem_insert_self)
    have hread := hrel.state.getAccount_eq (.inr hacc)
    have self := extcodehashStep_congr_state hs e1.state rfl
    rw [h] at self
    have hst : a1.state = e1.state.recordAccountRead (toAddressMasked word) :=
      congrArg Evm.state (Except.ok.inj self)
    rw [extcodehashStep_congr_state hs s hread, h]
    refine ⟨_, rfl, rfl, ?_⟩
    rw [hst]
    exact hrel.state.recordAccountRead _

private theorem sloadStep_keeps :
    KeepsAgreement account slot code (sloadStep (fork := fork) (Meter := Meter)) := by
  intro e1 e2 hrel _ _
  obtain ⟨s, rfl⟩ : ∃ s, e2 = { e1 with state := s } := ⟨_, hrel.rest⟩
  rcases hs : e1.stack.val with _ | ⟨word, rest⟩
  · simp only [sloadStep, popWord_of_nil hs, popWord_of_nil (evm := { e1 with state := s }) hs]
    exact ⟨fun _ h _ => h, fun _ h => by cases h⟩
  refine ⟨fun err h _ => ?_, fun a1 h reads => ?_⟩
  · rw [sloadStep_cons hs] at h
    rw [sloadStep_cons (evm := { e1 with state := s }) hs]
    by_cases berlin : fork ≥ .berlin <;>
      simp only [accessStorageKey, berlin, ↓reduceIte, Except.map] at h ⊢ <;> split at h <;>
      simp_all
  · have hslot := reads.slot e1.message.currentTarget (U256.toBeBytes word) (by
      rw [(reads_sloadStep hs h).2, Std.ExtTreeMap.getD_insert_self]
      exact Std.ExtTreeSet.mem_insert_self)
    have hread := hrel.state.getStorage_eq (.inr (.inr hslot))
    have self := sloadStep_congr_state hs e1.state rfl
    rw [h] at self
    have hst : a1.state =
        e1.state.recordStorageRead e1.message.currentTarget (U256.toBeBytes word) :=
      congrArg Evm.state (Except.ok.inj self)
    rw [sloadStep_congr_state hs s hread, h]
    refine ⟨_, rfl, rfl, ?_⟩
    rw [hst]
    exact hrel.state.recordStorageRead _ _

omit [GasMeter Meter] in
private theorem keepsAgreement_of_eq_map {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    {e1 : Evm fork Meter} {other after : State.TransactionState}
    (heq : run { e1 with state := other } = (fun a => { a with state := after }) <$> run e1)
    (hstate : ∀ a1, run e1 = .ok a1 → ReadsIn account slot a1.state →
      AgreesOn account slot code a1.state after) :
    (∀ err, run e1 = .error err → err.aborts = false →
        run { e1 with state := other } = .error err) ∧
      ∀ a1, run e1 = .ok a1 → ReadsIn account slot a1.state →
        ∃ a2, run { e1 with state := other } = .ok a2 ∧
          FrameAgrees account slot code a1 a2 := by
  rw [heq]
  exact ⟨fun err h _ => by rw [h]; rfl,
    fun a1 h reads => ⟨_, by rw [h]; rfl, rfl, hstate a1 h reads⟩⟩

private theorem tloadStep_keeps :
    KeepsAgreement account slot code (tloadStep (fork := fork) (Meter := Meter)) := by
  intro e1 e2 hrel _ _
  obtain ⟨s, rfl⟩ : ∃ s, e2 = { e1 with state := s } := ⟨_, hrel.rest⟩
  rcases hs : e1.stack.val with _ | ⟨word, rest⟩
  · simp only [tloadStep, popWord_of_nil hs, popWord_of_nil (evm := { e1 with state := s }) hs]
    exact ⟨fun _ h _ => h, fun _ h => by cases h⟩
  refine keepsAgreement_of_eq_map (after := s) ?_ fun a1 h _ => ?_
  · rw [tloadStep_cons hs, tloadStep_cons (evm := { e1 with state := s }) hs]
    simp only [hrel.state.getTransientStorage_eq]
    cases GasMeter.charge e1.gas GasCosts.OPCODE_TLOAD <;> rfl
  · rw [(tloadStep_sameContext h).state]
    exact hrel.state

private theorem tstoreStep_keeps :
    KeepsAgreement account slot code (tstoreStep (fork := fork) (Meter := Meter)) := by
  intro e1 e2 hrel _ _
  obtain ⟨s, rfl⟩ : ∃ s, e2 = { e1 with state := s } := ⟨_, hrel.rest⟩
  rcases hs : e1.stack.val with _ | ⟨word, _ | ⟨value, rest⟩⟩
  · simp only [tstoreStep, popWord_of_nil hs, popWord_of_nil (evm := { e1 with state := s }) hs]
    exact ⟨fun _ h _ => h, fun _ h => by cases h⟩
  · have hstack : e1.stack = ⟨[word], hs ▸ e1.stack.property⟩ := Subtype.ext hs
    have h1 : ∀ s', tstoreStep { e1 with state := s' } = .error .stackUnderflow := fun s' => by
      simp [tstoreStep, popWord, hstack, Stack.pop, bind, Except.bind, pure, Except.pure]
    rw [show tstoreStep e1 = .error .stackUnderflow from h1 e1.state, h1 s]
    exact ⟨fun _ h _ => h, fun _ h => by cases h⟩
  · have hstack : e1.stack = ⟨word :: value :: rest, hs ▸ e1.stack.property⟩ := Subtype.ext hs
    have heq : ∀ s', tstoreStep { e1 with state := s' } =
        (fun a => { a with state :=
          s'.setTransientStorage e1.message.currentTarget (U256.toBeBytes word) value }) <$>
          tstoreStep e1 := fun s' => by
      simp only [tstoreStep, popWord, chargeGas, advance, hstack, Stack.pop, bind, Except.bind,
        pure, Except.pure]
      cases GasMeter.charge e1.gas GasCosts.OPCODE_TSTORE <;> simp only [] <;> (try split) <;> rfl
    refine keepsAgreement_of_eq_map (heq s) fun a1 h _ => ?_
    have self := heq e1.state
    rw [h] at self
    have hst : a1.state =
        e1.state.setTransientStorage e1.message.currentTarget (U256.toBeBytes word) value :=
      congrArg Evm.state (Except.ok.inj self)
    rw [hst]
    exact hrel.state.setTransientStorage _ _ _

private theorem selfbalance_keeps :
    KeepsAgreement account slot code (fun evm : Evm fork Meter =>
      readFrame GasCosts.OPCODE_SELFBALANCE
        (fun evm => (evm.state.getAccount evm.message.currentTarget).balance)
        (recordAccountRead evm evm.message.currentTarget)) := by
  intro e1 e2 hrel _ hcurrent
  obtain ⟨s, rfl⟩ : ∃ s, e2 = { e1 with state := s } := ⟨_, hrel.rest⟩
  have heq : ∀ s', s'.getAccount e1.message.currentTarget =
      e1.state.getAccount e1.message.currentTarget →
      readFrame GasCosts.OPCODE_SELFBALANCE
          (fun evm => (evm.state.getAccount evm.message.currentTarget).balance)
          (recordAccountRead { e1 with state := s' } e1.message.currentTarget) =
        (fun a => { a with state := s'.recordAccountRead e1.message.currentTarget }) <$>
          readFrame GasCosts.OPCODE_SELFBALANCE
            (fun evm => (evm.state.getAccount evm.message.currentTarget).balance)
            (recordAccountRead e1 e1.message.currentTarget) := by
    intro s' hs'
    simp only [readFrame, recordAccountRead, chargeGas, pushWord, advance, bind, Except.bind,
      pure, Except.pure]
    cases GasMeter.charge e1.gas GasCosts.OPCODE_SELFBALANCE
    · rfl
    · dsimp only
      simp only [State.TransactionState.getAccount_recordAccountRead, hs']
      cases e1.stack.push (e1.state.getAccount e1.message.currentTarget).balance <;> rfl
  refine keepsAgreement_of_eq_map (heq s (hrel.state.getAccount_eq (.inr hcurrent)))
    fun a1 h _ => ?_
  have self := heq e1.state rfl
  rw [h] at self
  have hst : a1.state = e1.state.recordAccountRead e1.message.currentTarget :=
    congrArg Evm.state (Except.ok.inj self)
  rw [hst]
  exact hrel.state.recordAccountRead _

private theorem extcodesizeStep_keeps :
    KeepsAgreement account slot code
      (extcodesizeStep (fork := fork) (Meter := Meter)) := by
  intro e1 e2 hrel hcodes _
  obtain ⟨s, rfl⟩ : ∃ s, e2 = { e1 with state := s } := ⟨_, hrel.rest⟩
  rcases hs : e1.stack.val with _ | ⟨word, rest⟩
  · simp only [extcodesizeStep, popWord_of_nil hs,
      popWord_of_nil (evm := { e1 with state := s }) hs]
    exact ⟨fun _ h _ => h, fun _ h => by cases h⟩
  have hstack : e1.stack = ⟨word :: rest, hs ▸ e1.stack.property⟩ := Subtype.ext hs
  have room : ¬(rest.length = STACK_LIMIT) := by
    have := e1.stack.property
    rw [hs] at this
    simp only [List.length_cons] at this
    omega
  by_cases berlin : fork ≥ .berlin <;>
    simp only [extcodesizeStep, popWord, hstack, Stack.pop, accessAddress, berlin, ↓reduceIte,
      chargeGas, recordAccountRead, accountCode, pushWord, advance, bind, Except.bind, pure,
      Except.pure, Stack.push, State.TransactionState.getCode_recordAccountRead,
      State.TransactionState.getAccount_recordAccountRead]
  all_goals first
    | (have _ : fork ≥ .berlin := berlin
       generalize GasMeter.charge e1.gas (externalBaseCost fork
         (decide ¬Base.toAddressMasked word ∈ e1.substate.accessedAddresses)) = c)
    | generalize GasMeter.charge e1.gas (externalBaseCost fork false) = c
  all_goals
    cases c with
    | error e => exact ⟨fun _ h _ => h, fun _ h => by cases h⟩
    | ok g =>
      dsimp only
      rcases hcode : e1.state.getCode
          (e1.state.getAccount (Base.toAddressMasked word)).codeHash with e | bytes
      · simp only [Except.mapError]
        refine ⟨fun err h nab => ?_, fun a1 h _ => by cases h⟩
        cases h
        simp [EvmError.aborts] at nab
      · refine ⟨fun err h _ => ?_, fun a1 h reads => ?_⟩
        · simp [Except.mapError, room] at h
        · simp [Except.mapError, room] at h
          have ha := reads.account (Base.toAddressMasked word)
            (by simp [← h, State.TransactionState.recordAccountRead])
          have hacc := hrel.state.getAccount_eq (.inr ha)
          have hc := hrel.state.getCode_eq (hcodes _ ha)
          refine ⟨{ a1 with state := s.recordAccountRead (Base.toAddressMasked word) }, ?_, rfl,
            ?_⟩
          · simp [← h, hacc, hc, hcode, Except.mapError, room]
          · rw [← h]
            exact hrel.state.recordAccountRead _

omit [GasMeter Meter] in
private theorem keeps_of_error {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    {e1 : Evm fork Meter} {other : State.TransactionState} {error : EvmError}
    (h : ∀ s, run { e1 with state := s } = .error error) :
    (∀ err, run e1 = .error err → err.aborts = false →
        run { e1 with state := other } = .error err) ∧
      ∀ a1, run e1 = .ok a1 → ReadsIn account slot a1.state →
        ∃ a2, run { e1 with state := other } = .ok a2 ∧
          FrameAgrees account slot code a1 a2 := by
  have h1 : run e1 = .error error := h e1.state
  rw [h1, h other]
  exact ⟨fun _ h _ => h, fun _ h => by cases h⟩

private theorem extcodecopyStep_keeps :
    KeepsAgreement account slot code
      (extcodecopyStep (fork := fork) (Meter := Meter)) := by
  intro e1 e2 hrel hcodes _
  obtain ⟨s, rfl⟩ : ∃ s, e2 = { e1 with state := s } := ⟨_, hrel.rest⟩
  rcases hs : e1.stack.val with _ | ⟨word, _ | ⟨start, _ | ⟨offset, _ | ⟨size, rest⟩⟩⟩⟩
  all_goals have hstack := Subtype.ext (a2 := ⟨_, hs ▸ e1.stack.property⟩) hs
  iterate 4
    exact keeps_of_error (error := .stackUnderflow) fun s' => by
      simp [extcodecopyStep, popWord, hstack, Stack.pop, bind, Except.bind, pure, Except.pure]
  by_cases berlin : fork ≥ .berlin <;>
    simp only [extcodecopyStep, popWord, hstack, Stack.pop, accessAddress, berlin, ↓reduceIte,
      chargeGasAndMemory, chargeGas, recordAccountRead, accountCode, advance, bind, Except.bind,
      pure, Except.pure, State.TransactionState.getCode_recordAccountRead,
      State.TransactionState.getAccount_recordAccountRead]
  all_goals first
    | (have _ : fork ≥ .berlin := berlin
       generalize GasMeter.charge e1.gas (externalBaseCost fork
         (decide ¬Base.toAddressMasked word ∈ e1.substate.accessedAddresses) +
           GasCosts.OPCODE_COPY_PER_WORD * wordCount size.toNat +
           (extendMemory e1.memory.size [(start, size)]).cost) = c)
    | generalize GasMeter.charge e1.gas (externalBaseCost fork false +
           GasCosts.OPCODE_COPY_PER_WORD * wordCount size.toNat +
           (extendMemory e1.memory.size [(start, size)]).cost) = c
  all_goals
    cases c with
    | error e => exact ⟨fun _ h _ => h, fun _ h => by cases h⟩
    | ok g =>
      dsimp only
      rcases hcode : e1.state.getCode
          (e1.state.getAccount (Base.toAddressMasked word)).codeHash with e | bytes
      · simp only [Except.mapError]
        refine ⟨fun err h nab => ?_, fun a1 h _ => by cases h⟩
        cases h
        simp [EvmError.aborts] at nab
      · refine ⟨fun err h _ => ?_, fun a1 h reads => ?_⟩
        · simp [Except.mapError] at h
        · simp [Except.mapError] at h
          have ha := reads.account (Base.toAddressMasked word)
            (by simp [← h, State.TransactionState.recordAccountRead])
          have hacc := hrel.state.getAccount_eq (.inr ha)
          have hc := hrel.state.getCode_eq (hcodes _ ha)
          refine ⟨{ a1 with state := s.recordAccountRead (Base.toAddressMasked word) }, ?_, rfl,
            ?_⟩
          · simp [← h, hacc, hc, hcode, Except.mapError]
          · rw [← h]
            exact hrel.state.recordAccountRead _

/-- The write of SSTORE once it has read its slot: refill, pay, check the frame, write. -/
private def sstoreWrite (address : Address) (key : Bytes32) (original current new : U256)
    (cold : Bool) (evm : Evm fork Meter) : Except EvmError (Evm fork Meter) := do
  let evm := refillSlotStateGas evm address key (sstoreStateRefill fork original current new)
  let evm ← chargeGas evm (sstoreCost fork original current new cold)
  let evm ← chargeSlotStateGas evm address key (sstoreStateGas fork original current new)
  if evm.message.isStatic then
    throw .writeInStaticContext
  else
    let state ← (evm.state.setStorage address key new).mapError .state
    let refundCounter := evm.substate.refundCounter + sstoreRefund fork original current new
    return advance { evm with state, substate := { evm.substate with refundCounter } }

/-- The rest of SSTORE once it has popped its key and its word, and passed the gas check. -/
private def sstoreRest (word new : U256) (evm : Evm fork Meter) :
    Except EvmError (Evm fork Meter) :=
  let key := U256.toBeBytes word
  let address := evm.message.currentTarget
  let original := evm.state.getStorageOriginal address key
  let current := evm.state.getStorage address key
  let (cold, evm) := accessStorageKey evm address key
  let evm := recordStorageRead evm address key
  keepReads evm id (sstoreWrite address key original current new cold evm)

omit [GasMeter Meter] in
private theorem popWord_cons {evm : Evm fork Meter} {x : U256} {rest : List U256}
    (h : evm.stack.val = x :: rest) :
    ∃ after, popWord evm = .ok (x, after) ∧ after.stack.val = rest ∧ after.gas = evm.gas := by
  have hstack := Subtype.ext (a2 := ⟨_, h ▸ evm.stack.property⟩) h
  refine ⟨{ evm with stack := ⟨rest, ?_⟩ }, ?_, rfl, rfl⟩
  · have := evm.stack.property
    rw [h, List.length_cons] at this
    omega
  · simp [popWord, hstack, Stack.pop, bind, Except.bind, pure, Except.pure]

/-- A charge of state gas moves a replaced state through unchanged. -/
theorem chargeStateGas_withState (evm : Evm fork Meter) (other : State.TransactionState)
    (amount : Nat) :
    chargeStateGas { evm with state := other } amount =
      (fun after => { after with state := other }) <$> chargeStateGas evm amount := by
  simp only [chargeStateGas]
  cases GasMeter.chargeState evm.gas amount <;> rfl

/-- A refill of the state gas of a slot moves a replaced state through unchanged. -/
private theorem refillSlotStateGas_withState (evm : Evm fork Meter)
    (other : State.TransactionState) (address : Address) (key : Bytes32) (amount : Nat) :
    refillSlotStateGas { evm with state := other } address key amount =
      { refillSlotStateGas evm address key amount with state := other } := by
  unfold refillSlotStateGas
  dsimp only
  cases evm.message.txEnv.frame with
  | none => rfl
  | some view =>
    dsimp only
    by_cases hz : amount = 0
    · simp only [hz, ↓reduceIte]
    · by_cases ho : (evm.substate.frame.owner? address key).getD view.index = view.index
      · simp only [hz, ho, ↓reduceIte]
        rfl
      · simp only [hz, ho, ↓reduceIte]

/-- A charge of the state gas of a slot moves a replaced state through unchanged. -/
private theorem chargeSlotStateGas_withState (evm : Evm fork Meter)
    (other : State.TransactionState) (address : Address) (key : Bytes32) (amount : Nat) :
    chargeSlotStateGas { evm with state := other } address key amount =
      (fun after => { after with state := other }) <$>
        chargeSlotStateGas evm address key amount := by
  unfold chargeSlotStateGas
  rw [chargeStateGas_withState]
  cases chargeStateGas evm amount with
  | error e => rfl
  | ok mid =>
    simp only [Functor.map, Except.map, bind, Except.bind]
    cases mid.message.txEnv.frame with
    | none => rfl
    | some view =>
      dsimp only
      by_cases hz : amount = 0
      · simp only [hz, ↓reduceIte]
        rfl
      · simp only [hz, ↓reduceIte]
        rfl

private theorem sstoreWrite_keeps {address : Address} {key : Bytes32} {original current new : U256}
    {cold : Bool} {evm : Evm fork Meter} {other : State.TransactionState}
    (hag : AgreesOn account slot code evm.state other)
    (ha : address ∈ evm.state.accountWrites ∨ account address) :
    (∀ err, sstoreWrite address key original current new cold evm = .error err →
        err.aborts = false →
        sstoreWrite address key original current new cold { evm with state := other } =
          .error err) ∧
      ∀ a1, sstoreWrite address key original current new cold evm = .ok a1 →
        ∃ a2, sstoreWrite address key original current new cold { evm with state := other } =
          .ok a2 ∧ FrameAgrees account slot code a1 a2 := by
  simp only [sstoreWrite, refillSlotStateGas_withState, chargeGas_withState,
    chargeSlotStateGas_withState, bind_map_left]
  rcases h4 : chargeGas
      (refillSlotStateGas evm address key (sstoreStateRefill fork original current new))
      (sstoreCost fork original current new cold) with e | f4
  · exact ⟨fun _ h _ => h, fun _ h => by cases h⟩
  have s4 : f4.state = evm.state :=
    (chargeGas_sameContext h4).state.trans (state_refillSlotStateGas _ _ _ _)
  simp only [Base.ok_bind]
  rcases h5 : chargeSlotStateGas f4 address key (sstoreStateGas fork original current new) with
    e | f5
  · exact ⟨fun _ h _ => h, fun _ h => by cases h⟩
  have s5 : f5.state = evm.state := by
    obtain ⟨_, _, hc, rfl⟩ := chargeSlotStateGas_eq_ok h5
    exact (chargeStateGas_sameContext hc).state.trans s4
  simp only [Base.ok_bind]
  by_cases static : f5.message.isStatic = true
  · simp only [static, ↓reduceIte]
    exact ⟨fun _ h _ => h, fun _ h => by cases h⟩
  simp only [static, s5, Bool.false_eq_true, ↓reduceIte]
  have hset := hag.setStorage ha key new
  rcases hs1 : evm.state.setStorage address key new with e | st1 <;>
    rcases hs2 : other.setStorage address key new with e' | st2 <;>
    rw [hs1, hs2] at hset <;> simp only [Base.ExceptRel] at hset
  · subst hset
    exact ⟨fun _ h _ => h, fun _ h => by cases h⟩
  · simp only [Except.mapError, Base.ok_bind, pure, Except.pure]
    refine ⟨fun _ h _ => (by cases h), fun a1 h => ?_⟩
    cases h
    exact ⟨_, rfl, rfl, hset⟩

omit [GasMeter Meter] in
private theorem accessStorageKey_withState (evm : Evm fork Meter)
    (other : State.TransactionState) (address : Address) (key : Bytes32) :
    accessStorageKey { evm with state := other } address key =
      ((accessStorageKey evm address key).1,
        { (accessStorageKey evm address key).2 with state := other }) := by
  unfold accessStorageKey
  split <;> rfl

private theorem sstoreRest_error {word new : U256} {evm : Evm fork Meter} {err : EvmError}
    (h : sstoreRest word new evm = .error err) : err.aborts = true :=
  (keepReads_eq_error.mp h).2

private theorem keepReads_keeps {evm a1 : Evm fork Meter} {other : State.TransactionState}
    {x y : Except EvmError (Evm fork Meter)}
    (hag : AgreesOn account slot code evm.state other)
    (herr : ∀ err, x = .error err → err.aborts = false → y = .error err)
    (hok : ∀ a1, x = .ok a1 → ∃ a2, y = .ok a2 ∧ FrameAgrees account slot code a1 a2)
    (h : keepReads evm id x = .ok a1) :
    ∃ a2, keepReads { evm with state := other } id y = .ok a2 ∧
      FrameAgrees account slot code a1 a2 := by
  unfold keepReads at h ⊢
  rcases hx : x with e | r
  · rw [hx] at h
    by_cases hab : e.aborts = true
    · simp [hab] at h
    · simp only [hab] at h
      cases h
      rw [herr e hx (by simpa using hab)]
      exact ⟨exceptionalHalt { evm with state := other } e, by simp [hab], rfl, hag⟩
  · rw [hx] at h
    cases h
    obtain ⟨a2, hy, hfa⟩ := hok _ hx
    rw [hy]
    exact ⟨a2, rfl, hfa⟩

private theorem sstoreRest_ok {word new : U256} {evm a1 : Evm fork Meter}
    {other : State.TransactionState}
    (hag : AgreesOn account slot code evm.state other)
    (hcurrent : account evm.message.currentTarget)
    (hslot : slot evm.message.currentTarget (U256.toBeBytes word))
    (h : sstoreRest word new evm = .ok a1) :
    ∃ a2, sstoreRest word new { evm with state := other } = .ok a2 ∧
      FrameAgrees account slot code a1 a2 := by
  have horig := hag.getStorageOriginal_eq (.inr hslot)
  have hcur := hag.getStorage_eq (.inr (.inr hslot))
  simp only [sstoreRest] at h ⊢
  simp only [horig, hcur, accessStorageKey_withState]
  rcases hacc : accessStorageKey evm evm.message.currentTarget (U256.toBeBytes word) with
    ⟨cold, g⟩
  simp only [hacc] at h ⊢
  have sg : g.state = evm.state := by
    have := state_accessStorageKey evm evm.message.currentTarget (U256.toBeBytes word)
    rwa [hacc] at this
  have hagE : AgreesOn account slot code
      (recordStorageRead g evm.message.currentTarget (U256.toBeBytes word)).state
      (other.recordStorageRead evm.message.currentTarget (U256.toBeBytes word)) := by
    simp only [recordStorageRead, sg]
    exact hag.recordStorageRead _ _
  obtain ⟨herr, hok⟩ := sstoreWrite_keeps (original :=
    evm.state.getStorageOriginal evm.message.currentTarget (U256.toBeBytes word))
    (current := evm.state.getStorage evm.message.currentTarget (U256.toBeBytes word))
    (new := new) (cold := cold) (key := U256.toBeBytes word) hagE (.inr hcurrent)
  have hrec : recordStorageRead { g with state := other } evm.message.currentTarget
      (U256.toBeBytes word) =
      { recordStorageRead g evm.message.currentTarget (U256.toBeBytes word) with
        state := other.recordStorageRead evm.message.currentTarget (U256.toBeBytes word) } := rfl
  rw [hrec]
  exact keepReads_keeps hagE herr hok h

private theorem sstoreStep_eq (evm : Evm fork Meter) : sstoreStep evm = (do
    if fork ≥ .glamsterdam ∧ evm.message.isStatic then throw .writeInStaticContext
    let (word, evm) ← popWord evm
    let (new, evm) ← popWord evm
    if fork ≥ .istanbul ∧ GasMeter.gasLeft evm.gas ≤ GasCosts.CALL_STIPEND then
      throw .outOfGas
    else sstoreRest word new evm) := rfl

private theorem sstoreStep_keeps :
    KeepsAgreement account slot code (sstoreStep (fork := fork) (Meter := Meter)) := by
  intro e1 e2 hrel _ hcurrent
  obtain ⟨s, rfl⟩ : ∃ s, e2 = { e1 with state := s } := ⟨_, hrel.rest⟩
  by_cases static : fork ≥ .glamsterdam ∧ e1.message.isStatic = true
  · exact keeps_of_error (error := .writeInStaticContext) fun s' => by
      simp [sstoreStep, static, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
  rcases hs : e1.stack.val with _ | ⟨word, _ | ⟨new, rest⟩⟩
  all_goals have hstack := Subtype.ext (a2 := ⟨_, hs ▸ e1.stack.property⟩) hs
  iterate 2
    exact keeps_of_error (error := .stackUnderflow) fun s' => by
      simp [sstoreStep, static, popWord, hstack, Stack.pop, bind, Except.bind, pure, Except.pure]
  by_cases stipend : fork ≥ .istanbul ∧ GasMeter.gasLeft e1.gas ≤ GasCosts.CALL_STIPEND
  · exact keeps_of_error (error := .outOfGas) fun s' => by
      simp [sstoreStep, static, stipend, popWord, hstack, Stack.pop, bind, Except.bind, pure,
        Except.pure, throw, throwThe, MonadExceptOf.throw]
  obtain ⟨f1, hp1, hs1, g1⟩ := popWord_cons hs
  obtain ⟨f2, hp2, -, g2⟩ := popWord_cons hs1
  have c2 := (popWord_sameContext hp1).trans (popWord_sameContext hp2)
  have stipend' : ¬(fork ≥ .istanbul ∧ GasMeter.gasLeft f2.gas ≤ GasCosts.CALL_STIPEND) := by
    rwa [g2, g1]
  have k1 : sstoreStep e1 = sstoreRest word new f2 := by
    rw [sstoreStep_eq]
    simp only [static, ↓reduceIte, hp1, hp2, stipend', Base.ok_bind]
  have k2 : sstoreStep { e1 with state := s } = sstoreRest word new { f2 with state := s } := by
    rw [sstoreStep_eq]
    simp only [static, ↓reduceIte, popWord_withState, hp1, hp2, Base.map_ok, stipend', Base.ok_bind]
  refine ⟨fun err h nab => ?_, fun a1 h reads => ?_⟩
  · rw [k1] at h
    rw [sstoreRest_error h] at nab
    cases nab
  · have hslot := reads.slot _ _ (mem_storageReads_sstoreStep hs h)
    rw [k1] at h
    rw [k2]
    refine sstoreRest_ok (by rw [c2.state]; exact hrel.state) ?_ ?_ h
    · rw [c2.message]
      exact hcurrent
    · rw [c2.message]
      exact hslot

private theorem selfdestructTransfer_agrees {tx other : State.TransactionState}
    (hag : AgreesOn account slot code tx other) {originator beneficiary : Address}
    (ho : account originator) (hb : account beneficiary) :
    State.TransactionState.AgreesOnExcept account slot code
      (selfdestructTransfer fork tx originator beneficiary)
      (selfdestructTransfer fork other originator beneficiary) := by
  unfold selfdestructTransfer
  rw [hag.getAccount_eq (.inr ho)]
  split
  · refine (hag.moveEther fork (.inr ho) (.inr hb) _).bind fun hmid _ _ => ?_
    rw [hmid.tracker.createdAccounts]
    split
    · exact hmid.setAccountBalance fork (.inr ho) 0
    · exact hmid
  · exact (hag.createEther fork (.inr hb) _).bind fun hmid _ _ =>
      hmid.setAccountBalance fork (.inr ho) 0

omit [GasMeter Meter] in
private theorem finishSelfdestruct_keeps {beneficiary : Address} {refund : Nat}
    {evm : Evm fork Meter} {other : State.TransactionState}
    (hag : AgreesOn account slot code evm.state other)
    (ho : account evm.message.currentTarget) (hb : account beneficiary) :
    (∀ err, finishSelfdestruct fork beneficiary refund evm = .error err →
        finishSelfdestruct fork beneficiary refund { evm with state := other } = .error err) ∧
      ∀ a1, finishSelfdestruct fork beneficiary refund evm = .ok a1 →
        ∃ a2, finishSelfdestruct fork beneficiary refund { evm with state := other } = .ok a2 ∧
          FrameAgrees account slot code a1 a2 := by
  unfold finishSelfdestruct
  by_cases static : evm.message.isStatic = true
  · simp only [static, ↓reduceIte]
    exact ⟨fun _ h => h, fun _ h => by cases h⟩
  simp only [static, Bool.false_eq_true, ↓reduceIte, hag.getAccount_eq (.inr ho)]
  have ht := selfdestructTransfer_agrees (fork := fork) hag ho hb
  rcases ht1 : selfdestructTransfer fork evm.state evm.message.currentTarget beneficiary with
      e | st1 <;>
    rcases ht2 : selfdestructTransfer fork other evm.message.currentTarget beneficiary with
      e' | st2 <;>
    rw [ht1, ht2] at ht <;> simp only [Base.ExceptRel] at ht
  · subst ht
    exact ⟨fun _ h => h, fun _ h => by cases h⟩
  · simp only [Except.mapError, Base.ok_bind, pure, Except.pure]
    refine ⟨fun _ h => (by cases h), fun a1 h => ?_⟩
    cases h
    rw [ht.tracker.createdAccounts, ht.accountExistsAndIsEmpty_eq (.inr hb)]
    exact ⟨_, rfl, rfl, ht⟩

/-- The rest of SELFDESTRUCT once it has read its beneficiary: price, pay, then finish. -/
private def selfdestructWrite (beneficiary : Address) (cold : Bool) (evm : Evm fork Meter) :
    Except EvmError (Evm fork Meter) := do
  let originator := evm.message.currentTarget
  let createsAccount := selfdestructCreatesAccount fork evm.state originator beneficiary
  let refund :=
    if originator ∈ evm.substate.accountsToDelete then 0
    else (gasSchedule fork).REFUND_SELF_DESTRUCT
  let evm ← chargeGas evm (selfdestructCost fork cold createsAccount)
  let evm ← chargeStateGas evm (selfdestructStateGas fork createsAccount)
  finishSelfdestruct fork beneficiary refund evm

private theorem selfdestructStep_eq (evm : Evm fork Meter) : selfdestructStep fork evm = (do
    if fork ≥ .glamsterdam ∧ evm.message.isStatic then throw .writeInStaticContext
    let (word, evm) ← popWord evm
    let (cold, evm) := accessAddress evm (toAddressMasked word)
    checkGas evm (selfdestructCost fork cold false)
    let evm := recordAccountRead evm (toAddressMasked word)
    keepReads evm id (selfdestructWrite (toAddressMasked word) cold evm)) := rfl

private theorem selfdestructWrite_keeps {beneficiary : Address} {cold : Bool}
    {evm : Evm fork Meter} {other : State.TransactionState}
    (hag : AgreesOn account slot code evm.state other)
    (ho : account evm.message.currentTarget) (hb : account beneficiary) :
    (∀ err, selfdestructWrite beneficiary cold evm = .error err →
        selfdestructWrite beneficiary cold { evm with state := other } = .error err) ∧
      ∀ a1, selfdestructWrite beneficiary cold evm = .ok a1 →
        ∃ a2, selfdestructWrite beneficiary cold { evm with state := other } = .ok a2 ∧
          FrameAgrees account slot code a1 a2 := by
  have hcreates : selfdestructCreatesAccount fork other evm.message.currentTarget beneficiary =
      selfdestructCreatesAccount fork evm.state evm.message.currentTarget beneficiary := by
    unfold selfdestructCreatesAccount
    rw [hag.isAccountAlive_eq (.inr hb), hag.getAccount_eq (.inr ho),
      hag.accountExists_eq (.inr hb)]
  simp only [selfdestructWrite, hcreates, chargeGas_withState, chargeStateGas_withState,
    bind_map_left]
  rcases h4 : chargeGas evm (selfdestructCost fork cold
      (selfdestructCreatesAccount fork evm.state evm.message.currentTarget beneficiary)) with
    e | f4
  · exact ⟨fun _ h => h, fun _ h => by cases h⟩
  simp only [Base.ok_bind]
  rcases h5 : chargeStateGas f4 (selfdestructStateGas fork
      (selfdestructCreatesAccount fork evm.state evm.message.currentTarget beneficiary)) with
    e | f5
  · exact ⟨fun _ h => h, fun _ h => by cases h⟩
  simp only [Base.ok_bind]
  have c5 := (chargeGas_sameContext h4).trans (chargeStateGas_sameContext h5)
  exact finishSelfdestruct_keeps (by rw [c5.state]; exact hag) (by rw [c5.message]; exact ho) hb

omit [GasMeter Meter] in
/-- An access to an address moves a replaced state through unchanged. -/
theorem accessAddress_withState (evm : Evm fork Meter)
    (other : State.TransactionState) (address : Address) :
    accessAddress { evm with state := other } address =
      ((accessAddress evm address).1, { (accessAddress evm address).2 with state := other }) := by
  unfold accessAddress
  split <;> rfl

private theorem selfdestructStep_keeps :
    KeepsAgreement account slot code (selfdestructStep (Meter := Meter) fork) := by
  intro e1 e2 hrel _ hcurrent
  obtain ⟨s, rfl⟩ : ∃ s, e2 = { e1 with state := s } := ⟨_, hrel.rest⟩
  by_cases static : fork ≥ .glamsterdam ∧ e1.message.isStatic = true
  · exact keeps_of_error (error := .writeInStaticContext) fun s' => by
      simp [selfdestructStep, static, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
  rcases hs : e1.stack.val with _ | ⟨word, rest⟩
  · exact keeps_of_error (error := .stackUnderflow) fun s' => by
      simp [selfdestructStep_eq, static, popWord_of_nil (evm := { e1 with state := s' }) hs,
        bind, Except.bind]
  obtain ⟨f1, hp1, -, -⟩ := popWord_cons hs
  rcases hacc : accessAddress f1 (toAddressMasked word) with ⟨cold, g⟩
  have sg : g.state = e1.state ∧ g.message = e1.message := by
    obtain ⟨_, hg⟩ := accessAddress_snd f1 (toAddressMasked word)
    rw [hacc] at hg
    simp only at hg
    rw [hg]
    exact ⟨(popWord_sameContext hp1).state, (popWord_sameContext hp1).message⟩
  have hacc2 : accessAddress { f1 with state := s } (toAddressMasked word) =
      (cold, { g with state := s }) := by
    rw [accessAddress_withState, hacc]
  rcases hcheck : checkGas g (selfdestructCost fork cold false) with e | ⟨⟩
  · exact keeps_of_error (error := e) fun s' => by
      have hcheck2 : checkGas { g with state := s' } (selfdestructCost fork cold false) =
          .error e := hcheck
      rw [selfdestructStep_eq]
      simp only [static, ↓reduceIte, popWord_withState, hp1, Base.map_ok, Base.ok_bind,
        accessAddress_withState, hacc, hcheck2]
      rfl
  have hcheck2 : checkGas { g with state := s } (selfdestructCost fork cold false) = .ok () :=
    hcheck
  have k1 : selfdestructStep fork e1 = keepReads (recordAccountRead g (toAddressMasked word)) id
      (selfdestructWrite (toAddressMasked word) cold
        (recordAccountRead g (toAddressMasked word))) := by
    rw [selfdestructStep_eq]
    simp only [static, ↓reduceIte, hp1, Base.ok_bind, hacc, hcheck]
  have k2 : selfdestructStep fork { e1 with state := s } =
      keepReads { recordAccountRead g (toAddressMasked word) with
          state := s.recordAccountRead (toAddressMasked word) } id
        (selfdestructWrite (toAddressMasked word) cold
          { recordAccountRead g (toAddressMasked word) with
            state := s.recordAccountRead (toAddressMasked word) }) := by
    rw [selfdestructStep_eq]
    simp only [static, ↓reduceIte, popWord_withState, hp1, Base.map_ok, Base.ok_bind,
      accessAddress_withState, hacc, hcheck2]
    rfl
  refine ⟨fun err h nab => ?_, fun a1 h reads => ?_⟩
  · rw [k1] at h
    rw [(keepReads_eq_error.mp h).2] at nab
    cases nab
  · have hb : account (toAddressMasked word) := by
      refine reads.account _ ?_
      rcases accountReads_selfdestructStep hs h with ⟨ha, -⟩ | ha <;> rw [ha] <;>
        simp [Std.ExtTreeSet.mem_insert]
    rw [k1] at h
    rw [k2]
    have hag : AgreesOn account slot code
        (recordAccountRead g (toAddressMasked word)).state
        (s.recordAccountRead (toAddressMasked word)) := by
      simp only [recordAccountRead, sg.1]
      exact hrel.state.recordAccountRead _
    obtain ⟨herr, hok⟩ := selfdestructWrite_keeps (cold := cold) hag
      (by simp only [recordAccountRead, sg.2]; exact hcurrent) hb
    exact keepReads_keeps hag (fun err h _ => herr err h) hok h

/-- The part of SETCODEFROM after the record of the source, which keeps its reads. -/
private def setcodefromRest (fork : Base.Fork) (source : Address) (evm : Evm fork Meter) :
    Except EvmError (Evm fork Meter) := do
  if !(← validSource evm source) then
    let evm ← pushWord evm 0
    return advance evm
  let evm ← chargeGas evm GasCosts.WARM_ACCESS
  let current := evm.message.currentTarget
  let evm := recordAccountRead evm current
  let codeHash := (evm.state.getAccount source).codeHash
  let replaced := evm.state.pendingCode.getD current (evm.state.getAccount current).codeHash
  let evm ← if replaced ≠ codeHash then chargeGas evm GasCosts.ACCOUNT_WRITE else pure evm
  let evm := { evm with state := evm.state.setPendingCode current codeHash }
  let evm ← pushWord evm 1
  return advance evm

/-- The part of SETCODEFROM after the check of the own code, which keeps the read of the check. -/
private def setcodefromChecked (fork : Base.Fork) (word : U256) (own : Bool)
    (evm : Evm fork Meter) : Except EvmError (Evm fork Meter) := do
  unless own do throw .codeChangeInDelegatedContext
  let (cold, evm) := accessAddress evm (toAddressMasked word)
  let evm ← chargeGas evm (externalBaseCost fork cold)
  let evm := recordAccountRead evm (toAddressMasked word)
  keepReads evm id (setcodefromRest fork (toAddressMasked word) evm)

private theorem setcodefromStep_eq (evm : Evm fork Meter) : setcodefromStep fork evm = (do
    if evm.message.isStatic then throw .writeInStaticContext
    if Blocks.isSystemContract fork evm.message.currentTarget then
      throw .codeChangeInSystemContract
    let (word, evm) ← popWord evm
    let (own, evm) ← runsOwnCode evm
    keepReads evm id (setcodefromChecked fork word own evm)) := rfl

/-- The rest of SETCODEFROM keeps the reads it starts with. -/
private theorem accountReads_setcodefromRest {source x : Address} {evm a1 : Evm fork Meter}
    (h : setcodefromRest fork source evm = .ok a1) (hx : x ∈ evm.state.accountReads) :
    x ∈ a1.state.accountReads := by
  unfold setcodefromRest at h
  obtain ⟨valid, -, h⟩ := Base.bind_ok_iff.mp h
  split at h
  · obtain ⟨e3, h3, h⟩ := Base.bind_ok_iff.mp h
    cases h
    rw [show (advance e3).state = evm.state from (pushWord_sameContext h3).state]
    exact hx
  obtain ⟨e4, h4, h⟩ := Base.bind_ok_iff.mp h
  have hx4 : x ∈ (recordAccountRead e4 e4.message.currentTarget).state.accountReads := by
    simp only [recordAccountRead, (chargeGas_sameContext h4).state]
    exact (State.TransactionState.mem_accountReads_recordAccountRead _ _ _).mpr (.inr hx)
  dsimp only at h
  split at h
  · -- The charge and the record of the pending code hash keep the reads.
    obtain ⟨e7, h7, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨e6, h6, h⟩ := Base.bind_ok_iff.mp h
    cases h
    rw [show (advance e6).state = _ from (pushWord_sameContext h6).state]
    show x ∈ e7.state.accountReads
    rw [(chargeGas_sameContext h7).state]
    exact hx4
  · obtain ⟨e8, h8, h⟩ := Base.bind_ok_iff.mp h
    cases h8
    obtain ⟨e6, h6, h⟩ := Base.bind_ok_iff.mp h
    cases h
    rw [show (advance e6).state = _ from (pushWord_sameContext h6).state]
    exact hx4

omit [GasMeter Meter] in
/-- A push and an advance move a replaced state through, and keep agreeing states. -/
private theorem pushAdvance_keeps {evm : Evm fork Meter} {tx other : State.TransactionState}
    (hag : AgreesOn account slot code tx other) (x : U256) :
    (∀ err, (pushWord { evm with state := tx } x >>= fun e => pure (advance e)) = .error err →
        (pushWord { evm with state := other } x >>= fun e => pure (advance e)) = .error err) ∧
      ∀ a1, (pushWord { evm with state := tx } x >>= fun e => pure (advance e)) = .ok a1 →
        ∃ a2, (pushWord { evm with state := other } x >>= fun e => pure (advance e)) = .ok a2 ∧
          FrameAgrees account slot code a1 a2 := by
  have hp := pushWord_withState { evm with state := tx } other x
  rw [show ({ evm with state := other } : Evm fork Meter) =
    { ({ evm with state := tx } : Evm fork Meter) with state := other } from rfl, hp]
  rcases hpush : pushWord { evm with state := tx } x with e | p
  · exact ⟨fun _ h => by cases h; rfl, fun _ h => by cases h⟩
  · refine ⟨fun _ h => ?_, fun a1 h => ?_⟩
    · simp only [Base.ok_bind, pure, Except.pure, reduceCtorEq] at h
    simp only [Base.ok_bind, pure, Except.pure, Except.ok.injEq] at h
    simp only [Base.map_ok, Base.ok_bind, pure, Except.pure, Except.ok.injEq]
    subst h
    refine ⟨_, rfl, rfl, ?_⟩
    rw [show (advance p).state = tx from (pushWord_sameContext hpush).state]
    exact hag

private theorem setcodefromRest_keeps {source : Address} {evm : Evm fork Meter}
    {other : State.TransactionState}
    (hag : AgreesOn account slot code evm.state other) (hcodes : CodesIn account code evm.state)
    (hsrc : account source) (hcur : account evm.message.currentTarget) :
    (∀ err, setcodefromRest fork source evm = .error err →
        setcodefromRest fork source { evm with state := other } = .error err) ∧
      ∀ a1, setcodefromRest fork source evm = .ok a1 →
        ∃ a2, setcodefromRest fork source { evm with state := other } = .ok a2 ∧
          FrameAgrees account slot code a1 a2 := by
  -- The validity of the source reads the source account and its code, which agree.
  have hv : validSource { evm with state := other } source = validSource evm source := by
    unfold validSource
    dsimp only
    rw [hag.getAccountOptional_eq (.inr hsrc)]
    cases hacc : evm.state.getAccountOptional source with
    | none => rfl
    | some acct =>
      dsimp only
      have hhash : (evm.state.getAccount source).codeHash = acct.codeHash := by
        simp [State.TransactionState.getAccount, hacc]
      rw [hag.getCode_eq (hhash ▸ hcodes source hsrc), hag.tracker.createdAccounts]
  unfold setcodefromRest
  rw [hv]
  rcases hval : validSource evm source with e | valid
  · exact ⟨fun _ h => h, fun _ h => by cases h⟩
  simp only [Base.ok_bind]
  cases valid
  · -- An invalid source pushes 0 and keeps the state.
    split
    · exact pushAdvance_keeps (evm := evm) hag 0
    · rename_i hcond
      simp at hcond
  split
  · rename_i hcond
    simp at hcond
  rw [chargeGas_withState evm other]
  rcases hc : chargeGas evm GasCosts.WARM_ACCESS with e | g
  · exact ⟨fun _ h => by cases h; rfl, fun _ h => by cases h⟩
  simp only [Base.map_ok, Base.ok_bind]
  have cg := chargeGas_sameContext hc
  have hcur' : account g.message.currentTarget := by
    rw [cg.message]
    exact hcur
  -- Both frames read the same code hashes, at the source and at the current account.
  have hagR : AgreesOn account slot code
      (g.state.recordAccountRead g.message.currentTarget)
      (other.recordAccountRead g.message.currentTarget) := by
    rw [cg.state]
    exact hag.recordAccountRead _
  have hsrcAcc := hagR.getAccount_eq (.inr hsrc)
  have hcurAcc := hagR.getAccount_eq (.inr hcur')
  -- Both frames branch alike on whether the write changes the pending code hash.
  have hiff : ((other.recordAccountRead g.message.currentTarget).pendingCode.getD
      g.message.currentTarget ((other.recordAccountRead g.message.currentTarget).getAccount
        g.message.currentTarget).codeHash ≠
      ((other.recordAccountRead g.message.currentTarget).getAccount source).codeHash) ↔
    ((g.state.recordAccountRead g.message.currentTarget).pendingCode.getD
      g.message.currentTarget ((g.state.recordAccountRead g.message.currentTarget).getAccount
        g.message.currentTarget).codeHash ≠
      ((g.state.recordAccountRead g.message.currentTarget).getAccount source).codeHash) := by
    rw [hsrcAcc, hcurAcc, hagR.tracker.pendingCode]
  by_cases hne : (recordAccountRead g g.message.currentTarget).state.pendingCode.getD
      g.message.currentTarget ((recordAccountRead g g.message.currentTarget).state.getAccount
        g.message.currentTarget).codeHash ≠
      ((recordAccountRead g g.message.currentTarget).state.getAccount source).codeHash
  · -- A changed code hash is charged, then recorded in both states.
    have hne2 : (recordAccountRead ({ g with state := other } : Evm fork Meter)
        g.message.currentTarget).state.pendingCode.getD
        g.message.currentTarget ((recordAccountRead ({ g with state := other } : Evm fork Meter)
          g.message.currentTarget).state.getAccount g.message.currentTarget).codeHash ≠
        ((recordAccountRead ({ g with state := other } : Evm fork Meter)
          g.message.currentTarget).state.getAccount source).codeHash := hiff.mpr hne
    rw [ite_eq_left_of_eq_true _ _ (eq_true hne), ite_eq_left_of_eq_true _ _ (eq_true hne2)]
    simp only [recordAccountRead]
    rw [chargeGas_withState { g with state := g.state.recordAccountRead g.message.currentTarget }
      (other.recordAccountRead g.message.currentTarget)]
    rcases hc2 : chargeGas { g with state := g.state.recordAccountRead g.message.currentTarget }
        GasCosts.ACCOUNT_WRITE with e | g2
    · exact ⟨fun _ h => by cases h; rfl, fun _ h => by cases h⟩
    simp only [Base.map_ok, Base.ok_bind]
    have cg2 := chargeGas_sameContext hc2
    have hag2 : AgreesOn account slot code g2.state
        (other.recordAccountRead g.message.currentTarget) := by
      rw [cg2.state]
      exact hagR
    rw [hsrcAcc]
    exact pushAdvance_keeps
      (evm := { g2 with state := (g2.state.setPendingCode g.message.currentTarget
        ((g.state.recordAccountRead g.message.currentTarget).getAccount source).codeHash) })
      (hag2.setPendingCode g.message.currentTarget
        ((g.state.recordAccountRead g.message.currentTarget).getAccount source).codeHash) 1
  · -- An unchanged code hash is not charged.
    have hne2 : ¬(recordAccountRead ({ g with state := other } : Evm fork Meter)
        g.message.currentTarget).state.pendingCode.getD
        g.message.currentTarget ((recordAccountRead ({ g with state := other } : Evm fork Meter)
          g.message.currentTarget).state.getAccount g.message.currentTarget).codeHash ≠
        ((recordAccountRead ({ g with state := other } : Evm fork Meter)
          g.message.currentTarget).state.getAccount source).codeHash := fun h => hne (hiff.mp h)
    rw [ite_eq_right_of_eq_false _ _ (eq_false hne), ite_eq_right_of_eq_false _ _ (eq_false hne2)]
    simp only [recordAccountRead, pure, Except.pure, Base.ok_bind]
    rw [hsrcAcc]
    exact pushAdvance_keeps
      (evm := { g with state := ((g.state.recordAccountRead g.message.currentTarget).setPendingCode
        g.message.currentTarget
        ((g.state.recordAccountRead g.message.currentTarget).getAccount source).codeHash) })
      (hagR.setPendingCode g.message.currentTarget
        ((g.state.recordAccountRead g.message.currentTarget).getAccount source).codeHash) 1

omit [GasMeter Meter] in
/-- The check that a frame runs the own code of its account reads only agreeing data.

A delegate that the check reads joins the reads of its frame, so the sets must hold it. -/
private theorem runsOwnCode_congr {account : Address → Prop} {slot : Address → Bytes32 → Prop}
    {code : Hash32 → Prop} {evm : Evm fork Meter} {other : State.TransactionState}
    (hag : AgreesOn account slot code evm.state other) (hcodes : CodesIn account code evm.state)
    (hcur : account evm.message.currentTarget) :
    (∀ err, runsOwnCode evm = .error err → runsOwnCode { evm with state := other } = .error err) ∧
      ∀ own after, runsOwnCode evm = .ok (own, after) →
        (∀ address, address ∈ after.state.accountReads → account address) →
        ∃ other', runsOwnCode { evm with state := other } =
            .ok (own, { after with state := other' }) ∧
          AgreesOn account slot code after.state other' := by
  unfold runsOwnCode
  dsimp only
  rw [hag.getAccount_eq (.inr hcur)]
  by_cases hempty : (evm.state.getAccount evm.message.currentTarget).codeHash = EMPTY_CODE_HASH
  · simp only [hempty, ↓reduceIte, pure, Except.pure]
    refine ⟨fun _ h => (by cases h), fun own after h _ => ?_⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    exact ⟨other, rfl, hag⟩
  · simp only [hempty, ↓reduceIte]
    rw [hag.getCode_eq (hcodes _ hcur)]
    rcases hget : evm.state.getCode (evm.state.getAccount evm.message.currentTarget).codeHash with
      se | c
    · exact ⟨fun _ h => h, fun _ _ h => by cases h⟩
    · simp only [Except.mapError, Base.ok_bind, pure, Except.pure]
      split
      · next d hd =>
          refine ⟨fun _ h => (by cases h), fun own after h hreads => ?_⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
          -- The delegate is a recorded read of the frame, so the states agree on it.
          have hdd := hag.getAccount_eq (address := d) (.inr (hreads d
            ((State.TransactionState.mem_accountReads_recordAccountRead _ _ _).mpr (.inl rfl))))
          refine ⟨other.recordAccountRead d, ?_, hag.recordAccountRead d⟩
          simp only [recordAccountRead, State.TransactionState.getAccount_recordAccountRead]
          congr 3
          rw [hdd]
      · refine ⟨fun _ h => (by cases h), fun own after h _ => ?_⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
        exact ⟨other, rfl, hag⟩

omit [GasMeter Meter] in
private theorem keeps_of_error_pair
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    {e1 : Evm fork Meter} {other : State.TransactionState} {error : EvmError}
    (h1 : run e1 = .error error) (h2 : run { e1 with state := other } = .error error) :
    (∀ err, run e1 = .error err → err.aborts = false →
        run { e1 with state := other } = .error err) ∧
      ∀ a1, run e1 = .ok a1 → ReadsIn account slot a1.state →
        ∃ a2, run { e1 with state := other } = .ok a2 ∧
          FrameAgrees account slot code a1 a2 := by
  rw [h1, h2]
  exact ⟨fun _ h _ => h, fun _ h => by cases h⟩

/-- The part of SETCODEFROM after the check keeps the reads it starts with. -/
private theorem accountReads_setcodefromChecked {word : U256} {own : Bool} {x : Address}
    {evm a1 : Evm fork Meter} (h : setcodefromChecked fork word own evm = .ok a1)
    (hx : x ∈ evm.state.accountReads) : x ∈ a1.state.accountReads := by
  cases own
  · simp [setcodefromChecked, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  rcases hacc : accessAddress evm (toAddressMasked word) with ⟨cold, g⟩
  have sg : g.state = evm.state := by
    obtain ⟨_, hg⟩ := accessAddress_snd evm (toAddressMasked word)
    rw [hacc] at hg
    simp only at hg
    rw [hg]
  rcases hcharge : chargeGas g (externalBaseCost fork cold) with e | g2
  · simp [setcodefromChecked, hacc, hcharge, bind, Except.bind] at h
  have hmem : x ∈ (recordAccountRead g2 (toAddressMasked word)).state.accountReads := by
    simp only [recordAccountRead, (chargeGas_sameContext hcharge).state, sg]
    exact (State.TransactionState.mem_accountReads_recordAccountRead _ _ _).mpr (.inr hx)
  have k : setcodefromChecked fork word true evm =
      keepReads (recordAccountRead g2 (toAddressMasked word)) id
        (setcodefromRest fork (toAddressMasked word)
          (recordAccountRead g2 (toAddressMasked word))) := by
    simp only [setcodefromChecked, hacc, hcharge, Base.ok_bind]
    rfl
  rw [k] at h
  rcases keepReads_eq_ok h with hr | ⟨e, rfl⟩
  · exact accountReads_setcodefromRest hr hmem
  · exact hmem

private theorem setcodefromChecked_keeps {word : U256} {own : Bool} {g : Evm fork Meter}
    {other : State.TransactionState} (hag : AgreesOn account slot code g.state other)
    (hcodes : CodesIn account code g.state) (hcurrent : account g.message.currentTarget) :
    (∀ err, setcodefromChecked fork word own g = .error err → err.aborts = false →
        setcodefromChecked fork word own { g with state := other } = .error err) ∧
      ∀ a1, setcodefromChecked fork word own g = .ok a1 → ReadsIn account slot a1.state →
        ∃ a2, setcodefromChecked fork word own { g with state := other } = .ok a2 ∧
          FrameAgrees account slot code a1 a2 := by
  cases own
  · exact keeps_of_error (error := .codeChangeInDelegatedContext) fun s' => by
      simp [setcodefromChecked, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
  rcases hacc : accessAddress g (toAddressMasked word) with ⟨cold, g1⟩
  have sg : g1.state = g.state ∧ g1.message = g.message := by
    obtain ⟨_, hg⟩ := accessAddress_snd g (toAddressMasked word)
    rw [hacc] at hg
    simp only at hg
    rw [hg]
    exact ⟨rfl, rfl⟩
  rcases hcharge : chargeGas g1 (externalBaseCost fork cold) with e | g2
  · refine keeps_of_error_pair (error := e) ?_ ?_
    · simp only [setcodefromChecked, hacc, hcharge]
      rfl
    · have hcharge2 : chargeGas { g1 with state := other } (externalBaseCost fork cold) =
          .error e := by
        rw [chargeGas_withState, hcharge]
        rfl
      simp only [setcodefromChecked, accessAddress_withState, hacc, hcharge2]
      rfl
  have hcharge2 : chargeGas { g1 with state := other } (externalBaseCost fork cold) =
      .ok { g2 with state := other } := by
    rw [chargeGas_withState, hcharge]
    rfl
  have cg2 := chargeGas_sameContext hcharge
  have k1 : setcodefromChecked fork word true g =
      keepReads (recordAccountRead g2 (toAddressMasked word)) id
        (setcodefromRest fork (toAddressMasked word)
          (recordAccountRead g2 (toAddressMasked word))) := by
    simp only [setcodefromChecked, hacc, hcharge, Base.ok_bind]
    rfl
  have k2 : setcodefromChecked fork word true { g with state := other } =
      keepReads { recordAccountRead g2 (toAddressMasked word) with
          state := other.recordAccountRead (toAddressMasked word) } id
        (setcodefromRest fork (toAddressMasked word)
          { recordAccountRead g2 (toAddressMasked word) with
            state := other.recordAccountRead (toAddressMasked word) }) := by
    simp only [setcodefromChecked, accessAddress_withState, hacc, hcharge2, Base.ok_bind]
    rfl
  refine ⟨fun err h nab => ?_, fun a1 h reads => ?_⟩
  · rw [k1] at h
    rw [(keepReads_eq_error.mp h).2] at nab
    cases nab
  · rw [k1] at h
    rw [k2]
    have hst : (recordAccountRead g2 (toAddressMasked word)).state =
        g.state.recordAccountRead (toAddressMasked word) := by
      simp only [recordAccountRead, cg2.state, sg.1]
    have hmsg : (recordAccountRead g2 (toAddressMasked word)).message = g.message := by
      simp only [recordAccountRead, cg2.message, sg.2]
    -- The source is a recorded read of the result, so it is in the first set.
    have hsrc : account (toAddressMasked word) := by
      refine reads.account _ ?_
      have hmem : toAddressMasked word ∈
          (recordAccountRead g2 (toAddressMasked word)).state.accountReads := by
        rw [hst]
        exact (State.TransactionState.mem_accountReads_recordAccountRead _ _ _).mpr (.inl rfl)
      rcases keepReads_eq_ok h with hr | ⟨e, rfl⟩
      · exact accountReads_setcodefromRest hr hmem
      · exact hmem
    have hagR : AgreesOn account slot code
        (recordAccountRead g2 (toAddressMasked word)).state
        (other.recordAccountRead (toAddressMasked word)) := by
      rw [hst]
      exact hag.recordAccountRead _
    obtain ⟨herr, hok⟩ := setcodefromRest_keeps (fork := fork) (source := toAddressMasked word)
      hagR (by rw [hst]; exact hcodes) hsrc (by rw [hmsg]; exact hcurrent)
    exact keepReads_keeps hagR (fun err h _ => herr err h) hok h

private theorem setcodefromStep_keeps :
    KeepsAgreement account slot code (setcodefromStep (Meter := Meter) fork) := by
  intro e1 e2 hrel hcodes hcurrent
  obtain ⟨s, rfl⟩ : ∃ s, e2 = { e1 with state := s } := ⟨_, hrel.rest⟩
  by_cases static : e1.message.isStatic = true
  · exact keeps_of_error (error := .writeInStaticContext) fun s' => by
      simp [setcodefromStep, static, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
  by_cases system : Blocks.isSystemContract fork e1.message.currentTarget = true
  · exact keeps_of_error (error := .codeChangeInSystemContract) fun s' => by
      simp [setcodefromStep, static, system, throw, throwThe, MonadExceptOf.throw, bind,
        Except.bind]
  rcases hs : e1.stack.val with _ | ⟨word, rest⟩
  · exact keeps_of_error (error := .stackUnderflow) fun s' => by
      simp [setcodefromStep_eq, static, system, popWord_of_nil (evm := { e1 with state := s' }) hs,
        bind, Except.bind]
  obtain ⟨f1, hp1, -, -⟩ := popWord_cons hs
  have pf1 := popWord_sameContext hp1
  have hp2 : popWord ({ e1 with state := s } : Evm fork Meter) =
      .ok (word, { f1 with state := s }) := by
    rw [popWord_withState, hp1]
    rfl
  obtain ⟨hownErr, hownOk⟩ := runsOwnCode_congr (slot := slot) (evm := f1) (other := s)
    (by rw [pf1.state]; exact hrel.state) (by rw [pf1.state]; exact hcodes)
    (by rw [pf1.message]; exact hcurrent)
  rcases hr : runsOwnCode f1 with er | ⟨own, f2⟩
  · refine keeps_of_error_pair (error := er) ?_ ?_
    · simp [setcodefromStep_eq, static, system, hp1, hr, bind, Except.bind]
    · simp [setcodefromStep_eq, static, system, hp2, hownErr er hr, bind, Except.bind]
  have k1 : setcodefromStep fork e1 = keepReads f2 id (setcodefromChecked fork word own f2) := by
    simp [setcodefromStep_eq, static, system, hp1, hr, bind, Except.bind]
  refine ⟨fun err h nab => ?_, fun a1 h reads => ?_⟩
  · -- After the check, a failure that does not abort halts the frame with its reads.
    rw [k1] at h
    rw [(keepReads_eq_error.mp h).2] at nab
    cases nab
  rw [k1] at h
  -- The reads of the check stay in the result, so they are in the sets.
  have hgrow : ∀ x, x ∈ f2.state.accountReads → x ∈ a1.state.accountReads := by
    intro x hx
    rcases keepReads_eq_ok h with hc | ⟨e, rfl⟩
    · exact accountReads_setcodefromChecked hc hx
    · exact hx
  obtain ⟨s2, hr2, hag2⟩ := hownOk own f2 hr fun x hx => reads.account x (hgrow x hx)
  have k2 : setcodefromStep fork { e1 with state := s } =
      keepReads { f2 with state := s2 } id
        (setcodefromChecked fork word own { f2 with state := s2 }) := by
    simp [setcodefromStep_eq, static, system, hp2, hr2, bind, Except.bind]
  -- The check keeps the frame, or records the read of one account.
  have hmsg2 : f2.message = e1.message := by
    rcases runsOwnCode_frame hr with rfl | ⟨d, rfl⟩
    · exact pf1.message
    · exact pf1.message
  have hcodes2 : CodesIn account code f2.state := by
    rcases runsOwnCode_frame hr with rfl | ⟨d, rfl⟩
    · rw [pf1.state]
      exact hcodes
    · rw [show (recordAccountRead f1 d).state = f1.state.recordAccountRead d from rfl, pf1.state]
      exact hcodes
  obtain ⟨herr, hok⟩ := setcodefromChecked_keeps (fork := fork) (word := word) (own := own)
    hag2 hcodes2 (by rw [hmsg2]; exact hcurrent)
  rw [k2]
  refine keepReads_keeps hag2 herr (fun a1' h1 => ?_) h
  rw [h1] at h
  cases h
  exact hok _ h1 reads

private theorem accountStep_keeps {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hstep : accountStep fork op = some run) : KeepsAgreement account slot code run := by
  cases op <;> simp only [accountStep, Option.some.injEq, reduceCtorEq] at hstep
  all_goals (try split at hstep) <;> (try simp only [Option.some.injEq, reduceCtorEq] at hstep) <;>
    (try subst hstep)
  all_goals first
    | cases hstep
    | with_reducible exact balanceStep_keeps
    | with_reducible exact selfbalance_keeps
    | with_reducible exact extcodesizeStep_keeps
    | with_reducible exact extcodecopyStep_keeps
    | with_reducible exact extcodehashStep_keeps

private theorem storageStep_keeps {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hstep : storageStep op = some run) : KeepsAgreement account slot code run := by
  cases op <;> simp only [storageStep, Option.some.injEq, reduceCtorEq] at hstep <;> subst hstep
  · exact sloadStep_keeps
  · exact sstoreStep_keeps

private theorem transientStorageStep_keeps {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hstep : transientStorageStep fork op = some run) :
    KeepsAgreement account slot code run := by
  cases op <;> simp only [transientStorageStep, reduceCtorEq] at hstep <;> split at hstep <;>
    simp only [Option.some.injEq, reduceCtorEq] at hstep <;> subst hstep
  · exact tloadStep_keeps
  · exact tstoreStep_keeps

private theorem selfdestructOpStep_keeps {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hstep : selfdestructOpStep fork op = some run) :
    KeepsAgreement account slot code run := by
  cases op <;> simp only [selfdestructOpStep, Option.some.injEq, reduceCtorEq] at hstep
  subst hstep
  exact selfdestructStep_keeps

/-! ## The instructions of a frame transaction -/

omit [GasMeter Meter] in
private theorem bind_congr_ok {ε α β : Type} {x : Except ε α} {f g : α → Except ε β}
    (h : ∀ a, x = .ok a → f a = g a) : x >>= f = x >>= g := by
  cases hx : x with
  | error e => rfl
  | ok a => exact h a hx

private theorem txparamStep_stateFree :
    StateFree (txparamStep (fork := fork) (Meter := Meter)) := by
  intro evm other
  simp only [txparamStep]
  state_free

private theorem frameRead_stateFree :
    StateFree (framedataloadStep (fork := fork) (Meter := Meter)) ∧
      StateFree (frameparamStep (fork := fork) (Meter := Meter)) ∧
      StateFree (hasclaimStep (fork := fork) (Meter := Meter)) := by
  refine ⟨fun evm other => ?_, fun evm other => ?_, fun evm other => ?_⟩
  · simp only [framedataloadStep]
    state_free
  · simp only [frameparamStep]
    state_free
  · simp only [hasclaimStep]
    state_free

private theorem frameCopy_stateFree (base : Nat) (source : FrameView → U256 → Option ByteArray) :
    StateFree (frameCopy (fork := fork) (Meter := Meter) base source) := by
  intro evm other
  simp only [frameCopy]
  state_free

omit [GasMeter Meter] in
/-- The view of an assertion frame shows that an assertion frame runs. -/
private theorem assertFrame_of_assertView {evm : Evm fork Meter} {view : FrameView}
    (h : assertView evm = .ok view) : AssertFrame evm.message.txEnv := by
  obtain ⟨v, hv, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨frame, hf, h⟩ := Base.bind_ok_iff.mp h
  split at h
  · cases h
    exact ⟨view, frame, available_eq_ok hv, available_eq_ok hf, by assumption⟩
  · cases h

/-- TXTRACE gives the same value on agreeing states that hold every write, in an assertion frame.

Elsewhere it halts on both. -/
private theorem txtraceStep_withState (evm : Evm fork Meter) (other : State.TransactionState)
    (hag : AgreesOn account slot code evm.state other)
    (hwrites : AssertFrame evm.message.txEnv → WritesIn account slot evm.state) :
    txtraceStep { evm with state := other } =
      (fun after => { after with state := other }) <$> txtraceStep evm := by
  simp only [txtraceStep, popWord_withState, chargeGas_withState, bind_map_left, map_bind]
  refine bind_congr_ok fun ⟨_, e1⟩ h1 => ?_
  refine bind_congr_ok fun ⟨_, e2⟩ h2 => ?_
  refine bind_congr_ok fun e3 h3 => ?_
  have c := ((popWord_sameContext h1).trans (popWord_sameContext h2)).trans
    (chargeGas_sameContext h3)
  have hv' : assertView { e3 with state := other } = assertView e3 := rfl
  rw [hv']
  refine bind_congr_ok fun view hv => ?_
  -- The net change reads the values before the transaction of what it wrote, all agreed.
  have hassert : AssertFrame evm.message.txEnv := c.message ▸ assertFrame_of_assertView hv
  have hdiff : transactionDiff other view.receipts = transactionDiff e3.state view.receipts := by
    rw [c.state]
    exact transactionDiff_congr hag (hwrites hassert) _
  dsimp only
  rw [hdiff]
  state_free

/-- EVENTDATACOPY reads only the logs of the receipts, not the state. -/
private theorem eventdatacopyStep_stateFree :
    StateFree (eventdatacopyStep (fork := fork) (Meter := Meter)) := by
  intro evm other
  simp only [eventdatacopyStep, popWord_withState, chargeGasAndMemory_withState, bind_map_left,
    map_bind]
  refine bind_congr_ok fun ⟨_, e1⟩ h1 => ?_
  refine bind_congr_ok fun ⟨_, e2⟩ h2 => ?_
  refine bind_congr_ok fun ⟨_, e3⟩ h3 => ?_
  refine bind_congr_ok fun ⟨_, e4⟩ h4 => ?_
  refine bind_congr_ok fun e5 h5 => ?_
  have hv' : assertView { e5 with state := other } = assertView e5 := rfl
  rw [hv']
  refine bind_congr_ok fun view hv => ?_
  -- The data of the events comes from the receipts of the view.
  have hdata : ∀ index start size : U256,
      (transactionDiff other view.receipts).eventData index start size =
        (transactionDiff e5.state view.receipts).eventData index start size := fun _ _ _ => rfl
  dsimp only
  rw [hdata]
  state_free

/-- Two results of a step that fail alike or agree.

A failure that does not abort the run is the same in both.

A success with its reads in the sets gives agreeing frames. -/
private def ResultsAgree (account : Address → Prop) (slot : Address → Bytes32 → Prop)
    (code : Hash32 → Prop) (r1 r2 : Except EvmError (Evm fork Meter)) : Prop :=
  (∀ err, r1 = .error err → err.aborts = false → r2 = .error err) ∧
    ∀ a1, r1 = .ok a1 → ReadsIn account slot a1.state →
      ∃ a2, r2 = .ok a2 ∧ FrameAgrees account slot code a1 a2

omit [GasMeter Meter] in
/-- Two continuations of one result whose outcomes agree give outcomes that agree. -/
private theorem ResultsAgree.bind {α : Type} {x : Except EvmError α}
    {f g : α → Except EvmError (Evm fork Meter)}
    (h : ∀ a, x = .ok a → ResultsAgree account slot code (f a) (g a)) :
    ResultsAgree account slot code (x >>= f) (x >>= g) := by
  cases hx : x with
  | error e => exact ⟨fun err h _ => h, fun _ h => by cases h⟩
  | ok a => exact h a hx

omit [GasMeter Meter] in
/-- The same failure on both sides agrees. -/
private theorem ResultsAgree.error (e : EvmError) :
    ResultsAgree (fork := fork) (Meter := Meter) account slot code (.error e) (.error e) :=
  ⟨fun _ h _ => h, fun _ h => by cases h⟩

/-- APPROVE on agreeing frames fails alike or gives agreeing frames.

The sets must hold the current account, which is the payer, and what the transaction fixes. -/
private theorem approveStep_keeps (evm : Evm fork Meter) (other : State.TransactionState)
    (hframe : FrameReadsIn account slot evm.message.txEnv)
    (hag : AgreesOn account slot code evm.state other)
    (hcurrent : account evm.message.currentTarget) :
    ResultsAgree account slot code (approveStep evm) (approveStep { evm with state := other }) := by
  simp only [approveStep, popWord_withState, chargeGasAndMemory_withState, bind_map_left]
  refine ResultsAgree.bind fun ⟨start, e1⟩ h1 => ?_
  refine ResultsAgree.bind fun ⟨size, e2⟩ h2 => ?_
  refine ResultsAgree.bind fun ⟨scope, e3⟩ h3 => ?_
  refine ResultsAgree.bind fun e4 h4 => ?_
  have c := (((popWord_sameContext h1).trans (popWord_sameContext h2)).trans
    (popWord_sameContext h3)).trans (chargeGasAndMemory_sameContext h4)
  have hag4 : AgreesOn account slot code e4.state other := c.state ▸ hag
  dsimp only
  refine ResultsAgree.bind fun view hv => ?_
  refine ResultsAgree.bind fun frame hf => ?_
  -- A revert keeps the frame but stops it, so both reverts agree.
  have hrev : ResultsAgree account slot code
      (pure { e4 with running := false, error := some .revert })
      (pure { e4 with state := other, running := false, error := some .revert }) :=
    ⟨fun _ h _ => (by cases h), fun _ h _ => by cases h; exact ⟨_, rfl, rfl, hag4⟩⟩
  by_cases hm : frame.mode = FrameTransactions.FrameMode.assert
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hm), ite_eq_left_of_eq_true _ _ (eq_true hm)]
    exact ResultsAgree.error _
  rw [ite_eq_right_of_eq_false _ _ (eq_false hm), ite_eq_right_of_eq_false _ _ (eq_false hm)]
  by_cases ht : e4.message.currentTarget ≠ view.env.tx.resolveTarget frame
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ht), ite_eq_left_of_eq_true _ _ (eq_true ht)]
    exact hrev
  rw [ite_eq_right_of_eq_false _ _ (eq_false ht), ite_eq_right_of_eq_false _ _ (eq_false ht)]
  by_cases hs : 4 ≤ scope.toNat
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hs), ite_eq_left_of_eq_true _ _ (eq_true hs)]
    exact hrev
  rw [ite_eq_right_of_eq_false _ _ (eq_false hs), ite_eq_right_of_eq_false _ _ (eq_false hs)]
  -- The approval reads the payer, which runs the frame, and the nonce domain of the sender.
  have hview : evm.message.txEnv.frame = some view := c.message ▸ available_eq_ok hv
  obtain ⟨hsender, hslots, hnm⟩ := hframe view hview
  have htarget : account (view.env.tx.resolveTarget frame) := by
    rw [← Classical.not_not.mp ht, c.message]
    exact hcurrent
  have rel := attemptApproval_agrees (fork := fork) hag4 (available_eq_ok hf) htarget hsender
    hslots hnm (GasMeter.reservoir e4.gas) e4.substate.frame scope.toNat
  generalize attemptApproval fork e4.state view (GasMeter.reservoir e4.gas) e4.substate.frame
    scope.toNat = o1 at rel ⊢
  generalize attemptApproval fork other view (GasMeter.reservoir e4.gas) e4.substate.frame
    scope.toNat = o2 at rel ⊢
  cases o1 with
  | refused =>
    cases rel
    exact hrev
  | halted =>
    cases rel
    exact ResultsAgree.error _
  | aborted e =>
    exact ⟨fun _ h hab => (by cases h; cases hab), fun _ h _ => by cases h⟩
  | approved st1 pool' st =>
    obtain ⟨st2, rfl, hst⟩ := rel
    dsimp only
    rw [chargeStateGas_withState (evm := { e4 with state := st1 }) st2, bind_map_left]
    refine ResultsAgree.bind fun a ha => ?_
    -- The charge keeps the approved states, which agree.
    have hsa : a.state = st1 := (chargeStateGas_sameContext ha).state
    exact ⟨fun _ h _ => (by cases h), fun _ h _ => by
      cases h
      exact ⟨_, rfl, rfl, hsa ▸ hst⟩⟩

/-- Each instruction of a frame transaction fails alike or gives agreeing frames.

APPROVE reads the sender and its nonce domain, which the sets must hold.

In an assertion frame, TXTRACE reads the value before the transaction of each write.

So the sets must hold every write there. -/
private theorem frameStep_keeps {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hstep : frameStep fork op = some run) :
    ∀ e1 e2, FrameReadsIn account slot e1.message.txEnv →
      (AssertFrame e1.message.txEnv → .hegota ≤ fork → WritesIn account slot e1.state) →
      FrameAgrees account slot code e1 e2 → CodesIn account code e1.state →
      account e1.message.currentTarget →
      (∀ err, run e1 = .error err → err.aborts = false → run e2 = .error err) ∧
        ∀ a1, run e1 = .ok a1 → ReadsIn account slot a1.state →
          ∃ a2, run e2 = .ok a2 ∧ FrameAgrees account slot code a1 a2 := by
  intro e1 e2 hframe hwrites hrel _ hcurrent
  obtain ⟨s, rfl⟩ : ∃ s, e2 = { e1 with state := s } := ⟨_, hrel.rest⟩
  by_cases hop : op = .approve
  · subst hop
    unfold frameStep at hstep
    split at hstep
    · simp only [Option.some.injEq] at hstep
      subst hstep
      exact approveStep_keeps e1 s hframe hrel.state hcurrent
    · cases hstep
  -- Every other instruction keeps the state, and reads the same values from both.
  have hfree : run { e1 with state := s } =
      (fun after => { after with state := s }) <$> run e1 := by
    unfold frameStep at hstep
    split at hstep
    · cases op <;>
        simp only [Option.some.injEq, reduceCtorEq, Option.ite_none_right_eq_some] at hstep <;>
        (try replace hstep := hstep.2) <;> subst hstep
      case approve => exact absurd rfl hop
      case txparam => exact txparamStep_stateFree _ _
      case framedataload => exact frameRead_stateFree.1 _ _
      case frameparam => exact frameRead_stateFree.2.1 _ _
      case hasclaim => exact frameRead_stateFree.2.2 _ _
      case txtrace =>
        exact txtraceStep_withState _ _ hrel.state fun ha => hwrites ha (by assumption)
      case eventdatacopy => exact eventdatacopyStep_stateFree _ _
      all_goals exact frameCopy_stateFree _ _ _ _
    · cases hstep
  rw [hfree]
  refine ⟨fun err h _ => by rw [h]; rfl, fun a1 h _ => ⟨_, by rw [h]; rfl, rfl, ?_⟩⟩
  rw [(frameStep_sameContext hstep hop h).state]
  exact hrel.state

private theorem instruction_keeps {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hrun : instruction fork op = some run) :
    ∀ e1 e2, FrameReadsIn account slot e1.message.txEnv →
      (AssertFrame e1.message.txEnv → .hegota ≤ fork → WritesIn account slot e1.state) →
      FrameAgrees account slot code e1 e2 → CodesIn account code e1.state →
      account e1.message.currentTarget →
      (∀ err, run e1 = .error err → err.aborts = false → run e2 = .error err) ∧
        ∀ a1, run e1 = .ok a1 → ReadsIn account slot a1.state →
          ∃ a2, run e2 = .ok a2 ∧ FrameAgrees account slot code a1 a2 := by
  unfold instruction at hrun
  rcases orElse_eq_some hrun with hf | hrun
  · refine KeepsAgreement.inFrame ?_
    exact keepsAgreement_of_stateFree (stackOnlyStep_stateFree hf)
      fun h => (stackOnlyStep_sameContext hf h).state
  rcases orElse_eq_some hrun with hf | hrun
  · refine KeepsAgreement.inFrame ?_
    exact keepsAgreement_of_stateFree (controlFlowStep_stateFree hf)
      fun h => (controlFlowStep_sameContext hf h).state
  rcases orElse_eq_some hrun with hf | hrun
  · refine KeepsAgreement.inFrame ?_
    exact keepsAgreement_of_stateFree (memoryDataStep_stateFree hf)
      fun h => (memoryDataStep_sameContext hf h).state
  rcases orElse_eq_some hrun with hf | hrun
  · refine KeepsAgreement.inFrame ?_
    refine keepsAgreement_of_stateFree (returnOpStep_stateFree hf) fun h => ?_
    cases op <;> simp only [returnOpStep, Option.some.injEq, reduceCtorEq] at hf
    · subst hf
      exact (returnStep_sameContext h).state
    · split at hf
      · cases hf
        exact (revertStep_sameContext h).state
      · cases hf
  rcases orElse_eq_some hrun with hf | hrun
  · refine KeepsAgreement.inFrame ?_
    exact keepsAgreement_of_stateFree (environmentStep_stateFree hf)
      fun h => (environmentStep_sameContext hf h).state
  rcases orElse_eq_some hrun with hf | hrun
  · exact (accountStep_keeps hf).inFrame
  rcases orElse_eq_some hrun with hf | hrun
  · exact (storageStep_keeps hf).inFrame
  rcases orElse_eq_some hrun with hf | hrun
  · exact (transientStorageStep_keeps hf).inFrame
  rcases orElse_eq_some hrun with hf | hrun
  · refine KeepsAgreement.inFrame ?_
    refine keepsAgreement_of_stateFree (logOpStep_stateFree hf) fun h => ?_
    cases op <;> simp only [logOpStep, Option.some.injEq, reduceCtorEq] at hf
    subst hf
    obtain ⟨_, -, -, -, -, hs, -⟩ := logStep_eq_ok h
    exact hs
  rcases orElse_eq_some hrun with hf | hrun
  · exact (selfdestructOpStep_keeps hf).inFrame
  rcases orElse_eq_some hrun with hf | hf
  · exact frameStep_keeps hf
  · cases op <;> simp only [setcodefromOpStep, Option.some.injEq, reduceCtorEq] at hf
    subst hf
    exact setcodefromStep_keeps.inFrame

/-- Each instruction of the dispatch gives agreeing frames when it starts from agreeing frames.

In a frame transaction of EIP-8141, the sets must hold the sender and its nonce domain.

In an assertion frame, they must hold every write too. -/
theorem instruction_agrees {account : Address → Prop}
    {slot : Address → Bytes32 → Prop} {code : Hash32 → Prop} {op : Op}
    {run : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hrun : instruction fork op = some run) {e1 e2 : Evm fork Meter}
    -- APPROVE reads the nonce and the liveness of the sender, and the slots of its nonce keys.
    --
    -- It writes them through the nonce manager when the domain has keys, by EIP-8250.
    (hframe : FrameReadsIn account slot e1.message.txEnv)
    -- TXTRACE reads the value before the transaction of each account and slot written so far.
    --
    -- It runs only in an assertion frame, from the provisional fork, by EIP-7906.
    (hwrites : AssertFrame e1.message.txEnv → .hegota ≤ fork → WritesIn account slot e1.state)
    (hrel : FrameAgrees account slot code e1 e2)
    -- Each account of the first set needs its code hash empty, written, or in the code set.
    --
    -- The current account must be in the first set.
    --
    -- SELFDESTRUCT reads the balance of the current account to price a new account.
    (hcodes : CodesIn account code e1.state) (hcurrent : account e1.message.currentTarget) :
    -- A failure that does not abort the run comes before any read, so both frames fail alike.
    (∀ err, run e1 = .error err → err.aborts = false → run e2 = .error err) ∧
      -- A success needs the reads of the frame it gives in the sets.
      ∀ a1, run e1 = .ok a1 → ReadsIn account slot a1.state →
        ∃ a2, run e2 = .ok a2 ∧ FrameAgrees account slot code a1 a2 :=
  instruction_keeps hrun e1 e2 hframe hwrites hrel hcodes hcurrent

end EthLib.Execution.Evm
