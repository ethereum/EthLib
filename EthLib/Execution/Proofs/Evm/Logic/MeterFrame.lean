module

public import EthLib.Execution.Proofs.Evm.Logic.LessGas
public import EthLib.Execution.Proofs.Evm.Logic.MeterReach

/-!
# Proofs: frame safety under any lawful gas meter

A gas-monotone counter specification on supported code carries to any lawful gas meter.

Each successful step under the meter is matched by a counter step for every large enough budget.
-/

@[expose] public section

namespace EthLib.Execution.Evm.Logic

open EthLib.Base (Address Bytes32 Fork U256 bind_ok_iff byteAtOrZero)
open EthLib.Execution.State
open GasCosts

variable {fork : Fork} {M : Type}
variable {α β γ δ : Type}

-- Replacing the meter leaves exactly the twelve non-gas fields unchanged.
private def counter (s : Evm fork M) (g : Nat) : Evm fork Nat :=
  { pc := s.pc, stack := s.stack, memory := s.memory, code := s.code,
    validJumpDestinations := s.validJumpDestinations, gas := g, running := s.running,
    message := s.message, output := s.output, returnData := s.returnData,
    state := s.state, substate := s.substate, error := s.error }

-- A result with its frame moved to a counter of `g` gas.
private def pair {A : Type} (p : A × Evm fork M) (g : Nat) := (p.1, counter p.2 g)

-- Any requested lower bound on the remaining counter can be met by funding the input.
private def SimUp (P : α → Nat → Except EvmError β → Prop) (x : Except EvmError α)
    (y : Nat → Except EvmError β) : Prop :=
  ∀ a, x = .ok a → ∀ b, ∃ c : Nat, ∀ g ≥ c, P a b (y g)

-- The counter side succeeds with some counter of at least `b`, mapped by `f`.
private def Hit (f : α → Nat → β) (x : α) (b : Nat) (y : Except EvmError β) : Prop :=
  ∃ g ≥ b, y = .ok (f x g)

-- A successful run can cross a running frame or finish in a stopped frame without error.
private def Live (s : Evm fork M) : Prop := s.running = true ∨ s.error = none

-- A live frame under the meter has a counter frame with at least `b` gas.
private def FrameHit (s : Evm fork M) (b : Nat) (y : Except EvmError (Evm fork Nat)) : Prop :=
  Live s → Hit counter s b y

-- Ask for the budget required by the continuation as the output bound of the first action.
private theorem chainUp {P : γ → Nat → Except EvmError δ → Prop}
    {x : Except EvmError α} {y : Nat → Except EvmError β} {f : α → Nat → β}
    {l : α → Except EvmError γ} {r : β → Except EvmError δ}
    (one : SimUp (Hit f) x y)
    (two : ∀ a, x = .ok a → SimUp P (l a) (fun g => r (f a g))) :
    SimUp P (x >>= l) (fun g => y g >>= r) := by
  intro z ok b
  obtain ⟨a, ha, hz⟩ := bind_ok_iff.mp ok
  obtain ⟨d, hd⟩ := two a ha z hz b
  obtain ⟨c, hc⟩ := one a ha d
  refine ⟨c, fun g hg => ?_⟩
  obtain ⟨u, hu, he⟩ := hc g hg
  dsimp only
  rw [he]
  exact hd u hu

private theorem sameUp {P : γ → Nat → Except EvmError δ → Prop}
    {x : Except EvmError α} {l : α → Except EvmError γ} {r : Nat → α → Except EvmError δ}
    (two : ∀ a, SimUp P (l a) (fun g => r g a)) :
    SimUp P (x >>= l) (fun g => x >>= r g) := by
  intro z ok b
  obtain ⟨a, ha, hz⟩ := bind_ok_iff.mp ok
  rw [ha]
  exact two a z hz b

private theorem branchUp {P : α → Nat → Except EvmError β → Prop}
    {p : Prop} [Decidable p] {x x' : Except EvmError α} {y y' : Nat → Except EvmError β}
    (yes : SimUp P x y) (no : SimUp P x' y') :
    SimUp P (if p then x else x') (fun g => if p then y g else y' g) := by
  by_cases h : p <;> simp only [h, ↓reduceIte] <;> assumption

private theorem doneUp (x : Evm fork M) :
    SimUp FrameHit (pure x) (fun g => pure (counter x g)) := by
  intro z ok b
  cases ok
  exact ⟨b, fun g hg _ => ⟨g, hg, rfl⟩⟩

private theorem pureUp (f : α → Nat → β) (x : α) :
    SimUp (Hit f) (pure x) (fun g => pure (f x g)) := by
  intro z ok b
  cases ok
  exact ⟨b, fun g hg => ⟨g, hg, rfl⟩⟩

private theorem failUp {P : α → Nat → Except EvmError β → Prop}
    {e : EvmError} {y : Nat → Except EvmError β} : SimUp P (.error e) y := by
  intro a h
  cases h

private theorem popUp (s : Evm fork M) :
    SimUp (Hit pair) (popWord s) (fun g => popWord (counter s g)) := by
  unfold popWord
  refine sameUp fun p => ?_
  exact pureUp _ _

private theorem pushUp (s : Evm fork M) (x : U256) :
    SimUp (Hit counter) (pushWord s x) (fun g => pushWord (counter s g) x) := by
  unfold pushWord
  refine sameUp fun st => ?_
  exact pureUp _ _

variable [GasMeter M]

private theorem payUp (s : Evm fork M) (n : Nat) :
    SimUp (Hit counter) (chargeGas s n) (fun g => chargeGas (counter s g) n) := by
  intro z ok b
  obtain ⟨m, _, rfl⟩ := chargeGas_eq_ok_iff_charge.mp ok
  refine ⟨n + b, fun g hg => ⟨g - n, by omega, ?_⟩⟩
  exact chargeGas_eq_ok_iff_charge.mpr ⟨g - n, ite_eq_right (show ¬g < n by omega), rfl⟩

-- A continuation may mention the frame before the charge as well as the one after it.
private theorem paidUp {P : γ → Nat → Except EvmError δ → Prop} {s : Evm fork M} {n : Nat}
    {l : Evm fork M → Except EvmError γ} {r : Nat → Evm fork Nat → Except EvmError δ}
    (rest : ∀ t, SimUp P (l t) (fun g => r (g + n) (counter t g))) :
    SimUp P (chargeGas s n >>= l) (fun g => chargeGas (counter s g) n >>= r g) := by
  intro z ok b
  obtain ⟨t, ht, hz⟩ := bind_ok_iff.mp ok
  obtain ⟨m, _, rfl⟩ := chargeGas_eq_ok_iff_charge.mp ht
  obtain ⟨c, hc⟩ := rest _ z hz b
  refine ⟨c + n, fun g hg => ?_⟩
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (show n ≤ g by omega)
  rw [Nat.add_comm n u]
  have he : chargeGas (counter s (u + n)) n = .ok (counter s u) := by
    apply chargeGas_eq_ok_iff_charge.mpr
    refine ⟨u, (ite_eq_right (show ¬u + n < n by omega)).trans ?_, rfl⟩
    exact congrArg Except.ok (Nat.add_sub_cancel u n)
  dsimp only
  rw [he]
  exact hc u (by omega)

private theorem memoryUp (s : Evm fork M) (n : Nat) (rs : List (U256 × U256)) :
    SimUp (Hit counter) (chargeGasAndMemory s n rs)
      (fun g => chargeGasAndMemory (counter s g) n rs) := by
  dsimp only [chargeGasAndMemory, counter]
  refine chainUp (payUp s _) fun t _ => ?_
  exact pureUp _ _

/-- Lift each pop, payment, push and growth of memory in turn, then the end of the frame. -/
local macro "lift_chain" : tactic => `(tactic| repeat (first
  | exact doneUp _
  | refine chainUp (popUp _) fun ⟨_, _⟩ _ => ?_
  | refine chainUp (payUp _ _) fun _ _ => ?_
  | refine chainUp (pushUp _ _) fun _ _ => ?_
  | refine chainUp (memoryUp _ _ _) fun _ _ => ?_
  | exact failUp))

-- An instruction under the meter lifts to the same instruction under a counter.
private def LiftsRun (l : Evm fork M → Except EvmError (Evm fork M))
    (r : Evm fork Nat → Except EvmError (Evm fork Nat)) : Prop :=
  ∀ s, SimUp FrameHit (l s) (fun g => r (counter s g))

private theorem binaryUp (n : Nat) (f : U256 → U256 → U256) :
    LiftsRun (fork := fork) (M := M) (binaryOp n f) (binaryOp n f) := by
  intro s; unfold binaryOp; lift_chain

omit [GasMeter M] in
private theorem topicsUp (s : Evm fork M) (n : Nat) :
    SimUp (Hit pair) (popTopics s n) (fun g => popTopics (counter s g) n) := by
  induction n generalizing s with
  | zero => simp only [popTopics]; exact pureUp _ _
  | succ n ih =>
    simp only [popTopics]
    refine chainUp (popUp _) fun ⟨_, _⟩ _ => ?_
    dsimp only [pair]
    refine chainUp (ih _) fun ⟨_, _⟩ _ => ?_
    exact pureUp _ _

omit [GasMeter M] in
private theorem accessUp (s : Evm fork M) (g : Nat) (a : Address) :
    accessAddress (counter s g) a = pair (accessAddress s a) g := by
  unfold accessAddress
  split <;> rfl

omit [GasMeter M] in
private theorem accessKeyUp (s : Evm fork M) (g : Nat) (a : Address) (k : Bytes32) :
    accessStorageKey (counter s g) a k = pair (accessStorageKey s a k) g := by
  unfold accessStorageKey
  split <;> rfl

private theorem unaryOpUp (n : Nat) (f : U256 → U256) :
    LiftsRun (fork := fork) (M := M) (unaryOp n f) (unaryOp n f) := by
  intro s; unfold unaryOp; lift_chain

private theorem ternaryOpUp (n : Nat) (f : U256 → U256 → U256 → U256) :
    LiftsRun (fork := fork) (M := M) (ternaryOp n f) (ternaryOp n f) := by
  intro s; unfold ternaryOp; lift_chain

private theorem expStepUp :
    LiftsRun (fork := fork) (M := M) (expStep fork) (expStep fork) := by
  intro s; unfold expStep; lift_chain

private theorem keccak256StepUp :
    LiftsRun (fork := fork) (M := M) keccak256Step keccak256Step := by
  intro s; unfold keccak256Step; lift_chain

private theorem popStepUp :
    LiftsRun (fork := fork) (M := M) popStep popStep := by
  intro s; unfold popStep; lift_chain

private theorem pushNUp (n : Fin 33) :
    LiftsRun (fork := fork) (M := M) (pushN n) (pushN n) := by
  intro s; unfold pushN; lift_chain

private theorem dupNUp (n : Fin 16) :
    LiftsRun (fork := fork) (M := M) (dupN n) (dupN n) := by
  intro s
  unfold dupN
  refine chainUp (payUp s _) fun t _ => ?_
  dsimp only [counter]
  cases t.stack.val[n.val]? with
  | none => exact failUp
  | some x =>
    refine chainUp (pushUp _ _) fun _ _ => ?_
    exact doneUp _

private theorem swapNUp (n : Fin 16) :
    LiftsRun (fork := fork) (M := M) (swapN n) (swapN n) := by
  intro s
  unfold swapN
  refine chainUp (payUp s _) fun t _ => ?_
  dsimp only [counter]
  generalize t.stack = st
  rcases st with ⟨_ | ⟨x, xs⟩, h⟩
  · exact failUp
  dsimp only
  cases xs[n.val]? <;> first | exact failUp | exact doneUp _

private theorem dupnStepUp :
    LiftsRun (fork := fork) (M := M) dupnStep dupnStep := by
  intro s
  unfold dupnStep
  refine chainUp (payUp s _) fun t _ => ?_
  dsimp only [counter]
  cases decodeSingle (immediateByte t.code t.pc) with
  | none => exact failUp
  | some n =>
    dsimp only
    cases t.stack.val[n - 1]? <;> try exact failUp
    refine chainUp (pushUp _ _) fun _ _ => ?_
    exact doneUp _

private theorem swapnStepUp :
    LiftsRun (fork := fork) (M := M) swapnStep swapnStep := by
  intro s
  unfold swapnStep
  refine chainUp (payUp s _) fun t _ => ?_
  dsimp only [counter]
  cases decodeSingle (immediateByte t.code t.pc) with
  | none => exact failUp
  | some n =>
    dsimp only
    cases exchangeItems t.stack 0 n <;> first | exact failUp | exact doneUp _

private theorem exchangeStepUp :
    LiftsRun (fork := fork) (M := M) exchangeStep exchangeStep := by
  intro s
  unfold exchangeStep
  refine chainUp (payUp s _) fun t _ => ?_
  dsimp only [counter]
  cases decodePair (immediateByte t.code t.pc) with
  | none => exact failUp
  | some p =>
    obtain ⟨n, m⟩ := p
    dsimp only
    cases exchangeItems t.stack n m <;> first | exact failUp | exact doneUp _

omit [GasMeter M] in
private theorem stopStepUp :
    LiftsRun (fork := fork) (M := M) stopStep stopStep := by
  intro s
  unfold stopStep
  exact doneUp _

private theorem jumpStepUp :
    LiftsRun (fork := fork) (M := M) jumpStep jumpStep := by
  intro s
  unfold jumpStep; lift_chain
  dsimp only [counter, pair]
  split <;> lift_chain

private theorem jumpiStepUp :
    LiftsRun (fork := fork) (M := M) jumpiStep jumpiStep := by
  intro s
  unfold jumpiStep; lift_chain
  dsimp only [counter, pair]
  repeat' split
  all_goals lift_chain

private theorem jumpdestStepUp :
    LiftsRun (fork := fork) (M := M) jumpdestStep jumpdestStep := by
  intro s; unfold jumpdestStep; lift_chain

private theorem mloadStepUp :
    LiftsRun (fork := fork) (M := M) mloadStep mloadStep := by
  intro s; unfold mloadStep; lift_chain

private theorem mstoreStepUp :
    LiftsRun (fork := fork) (M := M) mstoreStep mstoreStep := by
  intro s; unfold mstoreStep; lift_chain

private theorem mstore8StepUp :
    LiftsRun (fork := fork) (M := M) mstore8Step mstore8Step := by
  intro s; unfold mstore8Step; lift_chain

private theorem mcopyStepUp :
    LiftsRun (fork := fork) (M := M) mcopyStep mcopyStep := by
  intro s; unfold mcopyStep; lift_chain

private theorem calldataloadStepUp :
    LiftsRun (fork := fork) (M := M) calldataloadStep calldataloadStep := by
  intro s; unfold calldataloadStep; lift_chain

private theorem copyToMemoryUp (n : Nat) (data : ByteArray) (s : Evm fork M) :
    SimUp FrameHit (copyToMemory n data s)
      (fun g => copyToMemory n data (counter s g)) := by
  unfold copyToMemory; lift_chain

private theorem returndatacopyStepUp :
    LiftsRun (fork := fork) (M := M) returndatacopyStep returndatacopyStep := by
  intro s
  unfold returndatacopyStep
  refine chainUp (popUp _) fun ⟨_, _⟩ _ => ?_
  refine chainUp (popUp _) fun ⟨_, _⟩ _ => ?_
  refine chainUp (popUp _) fun ⟨_, _⟩ _ => ?_
  dsimp only [counter, pair]
  refine chainUp (payUp _ _) fun _ _ => ?_
  dsimp only [counter, pair]
  split <;> try exact failUp
  exact doneUp _

private theorem blockhashStepUp :
    LiftsRun (fork := fork) (M := M) blockhashStep blockhashStep := by
  intro s; unfold blockhashStep; lift_chain

private theorem blobhashStepUp (h : .dencun ≤ fork) :
    LiftsRun (fork := fork) (M := M) (blobhashStep h) (blobhashStep h) := by
  intro s; unfold blobhashStep; lift_chain

private theorem tloadStepUp :
    LiftsRun (fork := fork) (M := M) tloadStep tloadStep := by
  intro s; unfold tloadStep; lift_chain

private theorem tstoreStepUp :
    LiftsRun (fork := fork) (M := M) tstoreStep tstoreStep := by
  intro s
  unfold tstoreStep; lift_chain
  dsimp only [counter, pair]
  split <;> lift_chain

private theorem vouchStepUp :
    LiftsRun (fork := fork) (M := M) vouchStep vouchStep := by
  intro s
  unfold vouchStep; lift_chain
  dsimp only [counter, pair]
  split <;> lift_chain

private theorem logStepUp (n : Nat) :
    LiftsRun (fork := fork) (M := M) (logStep n) (logStep n) := by
  intro s
  unfold logStep
  refine chainUp (popUp _) fun ⟨_, _⟩ _ => ?_
  refine chainUp (popUp _) fun ⟨_, _⟩ _ => ?_
  refine chainUp (topicsUp _ _) fun ⟨_, _⟩ _ => ?_
  refine chainUp (memoryUp _ _ _) fun _ _ => ?_
  dsimp only [counter, pair]
  split <;> try exact failUp
  exact doneUp _

private theorem balanceStepUp :
    LiftsRun (fork := fork) (M := M) balanceStep balanceStep := by
  intro s
  unfold balanceStep
  refine chainUp (popUp _) fun ⟨_, _⟩ _ => ?_
  simp only [pair, accessUp]
  refine chainUp (payUp (M := M) _ _) fun _ _ => ?_
  refine chainUp (pushUp _ _) fun _ _ => ?_
  exact doneUp _

private theorem extcodesizeStepUp :
    LiftsRun (fork := fork) (M := M) extcodesizeStep extcodesizeStep := by
  intro s
  unfold extcodesizeStep
  refine chainUp (popUp _) fun ⟨_, _⟩ _ => ?_
  simp only [pair, accessUp]
  refine chainUp (payUp (M := M) _ _) fun _ _ => ?_
  refine sameUp fun _ => ?_
  refine chainUp (pushUp _ _) fun _ _ => ?_
  exact doneUp _

private theorem extcodecopyStepUp :
    LiftsRun (fork := fork) (M := M) extcodecopyStep extcodecopyStep := by
  intro s
  unfold extcodecopyStep
  refine chainUp (popUp _) fun ⟨_, _⟩ _ => ?_
  refine chainUp (popUp _) fun ⟨_, _⟩ _ => ?_
  refine chainUp (popUp _) fun ⟨_, _⟩ _ => ?_
  refine chainUp (popUp _) fun ⟨_, _⟩ _ => ?_
  simp only [pair, accessUp]
  refine chainUp (memoryUp (M := M) _ _ _) fun _ _ => ?_
  refine sameUp fun _ => ?_
  exact doneUp _

private theorem extcodehashStepUp :
    LiftsRun (fork := fork) (M := M) extcodehashStep extcodehashStep := by
  intro s
  unfold extcodehashStep
  refine chainUp (popUp _) fun ⟨_, _⟩ _ => ?_
  simp only [pair, accessUp]
  refine chainUp (payUp (M := M) _ _) fun _ _ => ?_
  refine chainUp (pushUp _ _) fun _ _ => ?_
  exact doneUp _

private theorem sloadStepUp :
    LiftsRun (fork := fork) (M := M) sloadStep sloadStep := by
  intro s
  unfold sloadStep
  refine chainUp (popUp _) fun ⟨_, _⟩ _ => ?_
  simp only [pair, accessKeyUp]
  dsimp only [counter, pair]
  refine chainUp (payUp (M := M) _ _) fun _ _ => ?_
  refine chainUp (pushUp _ _) fun _ _ => ?_
  exact doneUp _

private theorem readUp {n : Nat} {f : Evm fork M → U256} {h : Evm fork Nat → U256}
    (eq : ∀ s g, h (counter s g) = f s) :
    LiftsRun (readFrame n f) (readFrame n h) := by
  intro s
  unfold readFrame
  refine chainUp (payUp s _) fun t _ => ?_
  simp only [eq]
  refine chainUp (pushUp _ _) fun _ _ => ?_
  exact doneUp _

private theorem numberUp {n : Nat} {f : Evm fork M → Nat} {h : Evm fork Nat → Nat}
    (eq : ∀ s g, h (counter s g) = f s) :
    LiftsRun (readNumber n f) (readNumber n h) := by
  intro s
  simp only [readNumber, eq]
  split
  · exact readUp (f := fun _ => BitVec.ofNat 256 (f s)) (fun _ _ => rfl) s
  · intro z ok
    obtain ⟨_, _, bad⟩ := bind_ok_iff.mp ok
    cases bad

private theorem outputUp (s : Evm fork M) :
    SimUp (Hit counter) (haltWithOutput s) (fun g => haltWithOutput (counter s g)) := by
  unfold haltWithOutput
  refine chainUp (popUp _) fun ⟨_, _⟩ _ => ?_
  refine chainUp (popUp _) fun ⟨_, _⟩ _ => ?_
  refine chainUp (memoryUp _ _ _) fun _ _ => ?_
  exact pureUp _ _

private theorem returnUp : LiftsRun (M := M) (fork := fork) returnStep returnStep := by
  intro s z ok b
  obtain ⟨c, hc⟩ := outputUp s z ok b
  exact ⟨c, fun g hg _ => hc g hg⟩

private theorem revertUp : LiftsRun (M := M) (fork := fork) revertStep revertStep := by
  intro s
  unfold revertStep
  refine chainUp (outputUp s) fun _ _ => ?_
  exact doneUp _

private theorem stateUp (s : Evm fork M) (n : Nat) :
    SimUp (Hit counter) (chargeStateGas s n) (fun g => chargeStateGas (counter s g) n) := by
  intro z ok b
  obtain ⟨m, _, he⟩ := bind_ok_iff.mp ok
  cases he
  refine ⟨n + b, fun g hg => ⟨g - n, by omega, ?_⟩⟩
  exact chargeGas_eq_ok_iff_charge.mpr ⟨g - n, ite_eq_right (show ¬g < n by omega), rfl⟩

private theorem guardUp {P : α → Nat → Except EvmError β → Prop}
    {x : Except EvmError α} {y : Nat → Except EvmError β}
    {l : Prop} [Decidable l] {r : Nat → Prop} [∀ g, Decidable (r g)]
    {e : Except EvmError α} {d : Nat → Except EvmError β}
    (bad : ∀ z, e ≠ .ok z) (pass : ∃ c, ∀ g ≥ c, ¬r g) (rest : SimUp P x y) :
    SimUp P (if l then e else x) (fun g => if r g then d g else y g) := by
  intro z ok b
  split at ok
  · exact (bad z ok).elim
  obtain ⟨c, hc⟩ := rest z ok b
  obtain ⟨u, hu⟩ := pass
  refine ⟨c + u, fun g hg => ?_⟩
  simp only [hu g (by omega), ↓reduceIte]
  exact hc g (by omega)

private theorem checkUp {P : α → Nat → Except EvmError β → Prop}
    {s : Evm fork M} {n : Nat} {x : Unit → Except EvmError α}
    {y : Nat → Unit → Except EvmError β} (rest : SimUp P (x ()) (fun g => y g ())) :
    SimUp P (checkGas s n >>= x) (fun g => checkGas (counter s g) n >>= y g) := by
  intro z ok b
  obtain ⟨⟨⟩, _, hz⟩ := bind_ok_iff.mp ok
  obtain ⟨c, hc⟩ := rest z hz b
  refine ⟨c + n, fun g hg => ?_⟩
  have h : ¬(fork ≥ .glamsterdam ∧ GasMeter.gasLeft (counter s g).gas < n) :=
    fun h => (show ¬g < n by omega) h.2
  simp only [checkGas, h, ↓reduceIte]
  exact hc g (by omega)

private theorem keepUp {P : α → Nat → Except EvmError β → Prop}
    {s : Evm fork M} {t : Nat → Evm fork Nat} {f : Evm fork M → α} {h : Evm fork Nat → β}
    {x : Except EvmError α} {y : Nat → Except EvmError β}
    (dead : ∀ e b r, P (f (exceptionalHalt s e)) b r)
    (pres : ∀ z b r, P z b r → ∀ u, P z b (keepReads u h r)) (rest : SimUp P x y) :
    SimUp P (keepReads s f x) (fun g => keepReads (t g) h (y g)) := by
  intro z ok b
  rcases keepReads_eq_ok ok with ok | ⟨e, rfl⟩
  · obtain ⟨c, hc⟩ := rest z ok b
    exact ⟨c, fun g hg => pres _ _ _ (hc g hg) _⟩
  · exact ⟨0, fun _ _ => dead e _ _⟩

private theorem keepFrame {s : Evm fork M} {t : Nat → Evm fork Nat}
    {x : Except EvmError (Evm fork M)} {y : Nat → Except EvmError (Evm fork Nat)}
    (rest : SimUp FrameHit x y) :
    SimUp FrameHit (keepReads s id x) (fun g => keepReads (t g) id (y g)) := by
  refine keepUp (fun _ _ _ live => ?_) (fun z b r hr u live => ?_) rest
  · rcases live with h | h <;> cases h
  · obtain ⟨g, hg, rfl⟩ := hr live
    exact ⟨g, hg, rfl⟩

omit [GasMeter M] in
private theorem recordUp (s : Evm fork M) (g : Nat) (a : Address) (k : Bytes32) :
    recordStorageRead (counter s g) a k = counter (recordStorageRead s a k) g := rfl

-- One counter refills nothing, and a refill for a slot changes only its meter and frame state.
private theorem refillSlotUp (s : Evm fork M) (g : Nat) (a : Address) (k : Bytes32) (n : Nat) :
    refillSlotStateGas (counter s g) a k n = counter (refillSlotStateGas s a k n) g := by
  unfold refillSlotStateGas
  dsimp only [counter]
  cases s.message.txEnv.frame with
  | none => rfl
  | some view => dsimp only; split <;> rfl

-- A charge of state gas for a slot lifts as the charge of state gas does.
private theorem slotUp (s : Evm fork M) (a : Address) (k : Bytes32) (n : Nat) :
    SimUp (Hit counter) (chargeSlotStateGas s a k n)
      (fun g => chargeSlotStateGas (counter s g) a k n) := by
  unfold chargeSlotStateGas
  refine chainUp (stateUp s n) fun t _ => ?_
  dsimp only [counter]
  cases t.message.txEnv.frame with
  | none => exact pureUp _ _
  | some view =>
    dsimp only
    split
    · exact pureUp _ _
    · exact pureUp _ _

private theorem sstoreUp : LiftsRun (M := M) (fork := fork) sstoreStep sstoreStep := by
  intro s
  unfold sstoreStep
  dsimp only [counter]
  by_cases h : fork ≥ .glamsterdam ∧ s.message.isStatic <;> simp only [h, ↓reduceIte]
  · exact failUp
  refine chainUp (popUp _) fun ⟨key, _⟩ _ => ?_
  dsimp only [pair]
  refine chainUp (popUp _) fun ⟨val, t⟩ _ => ?_
  refine guardUp (fun _ h => by cases h) ⟨CALL_STIPEND + 1, ?_⟩ ?_
  · intro g hg h
    exact (Nat.not_le_of_lt hg) h.2
  simp only [pair, accessKeyUp, recordUp]
  refine keepFrame ?_
  simp only [refillSlotUp]
  dsimp only [counter]
  refine chainUp (payUp (M := M) _ _) fun _ _ => ?_
  refine chainUp (slotUp _ _ _ _) fun _ _ => ?_
  dsimp only [counter]
  split <;> try exact failUp
  refine sameUp fun _ => ?_
  exact doneUp _

omit [GasMeter M] in
private theorem finishUp (a : Address) (n : Nat) :
    LiftsRun (M := M) (finishSelfdestruct fork a n) (finishSelfdestruct fork a n) := by
  intro s
  dsimp only [finishSelfdestruct, counter]
  split <;> try exact failUp
  refine sameUp fun _ => ?_
  exact doneUp _

private theorem destroyUp :
    LiftsRun (M := M) (selfdestructStep fork) (selfdestructStep fork) := by
  intro s
  dsimp only [selfdestructStep, counter]
  by_cases h : fork ≥ .glamsterdam ∧ s.message.isStatic <;> simp only [h, ↓reduceIte]
  · exact failUp
  refine chainUp (popUp _) fun ⟨_, _⟩ _ => ?_
  simp only [pair, accessUp]
  refine checkUp ?_
  refine keepFrame ?_
  refine paidUp fun _ => ?_
  dsimp +instances only [recordAccountRead, counter]
  refine chainUp (stateUp (M := M) _ _) fun _ _ => ?_
  exact finishUp _ _ _

-- A child request need only be recognized, not executed by the counter machine.
private def StepHit (r : StepResult fork M) (b : Nat)
    (y : Except EvmError (StepResult fork Nat)) : Prop :=
  match r with
  | .next t => Live t → ∃ g ≥ b, y = .ok (.next (counter t g))
  | .child .. => ∃ s m k, y = .ok (.child s m k)

private theorem keepStep {s : Evm fork M} {t : Nat → Evm fork Nat}
    {x : Except EvmError (StepResult fork M)} {y : Nat → Except EvmError (StepResult fork Nat)}
    (rest : SimUp StepHit x y) :
    SimUp StepHit (keepReads s .next x) (fun g => keepReads (t g) .next (y g)) := by
  refine keepUp (fun _ _ _ live => ?_) (fun z b r hr u => ?_) rest
  · rcases live with h | h <;> cases h
  · cases z with
    | next z =>
      intro live
      obtain ⟨g, hg, rfl⟩ := hr live
      exact ⟨g, hg, rfl⟩
    | child =>
      obtain ⟨a, m, k, rfl⟩ := hr
      exact ⟨a, m, k, rfl⟩

omit [GasMeter M] in
private theorem asStep {x : Except EvmError (Evm fork M)}
    {y : Nat → Except EvmError (Evm fork Nat)} (h : SimUp FrameHit x y) :
    SimUp StepHit (.next <$> x) (fun g => .next <$> y g) := by
  intro r ok b
  cases hx : x with
  | error e => rw [hx] at ok; cases ok
  | ok z =>
    rw [hx] at ok
    cases ok
    obtain ⟨c, hc⟩ := h z hx b
    refine ⟨c, fun g hg live => ?_⟩
    obtain ⟨u, hu, he⟩ := hc g hg live
    exact ⟨u, hu, by simp only [he]; rfl⟩

omit [GasMeter M] in
private theorem valueUp (kind : CallKind) (s : Evm fork M) :
    SimUp (Hit pair) (popCallValue kind s) (fun g => popCallValue kind (counter s g)) := by
  unfold popCallValue
  split
  · exact popUp _
  · exact pureUp _ _

omit [GasMeter M] in
private theorem operandsUp (kind : CallKind) (s : Evm fork M) :
    SimUp (Hit pair) (popCallOperands kind s)
      (fun g => popCallOperands kind (counter s g)) := by
  unfold popCallOperands
  refine chainUp (popUp _) fun ⟨_, _⟩ _ => ?_
  refine chainUp (popUp _) fun ⟨_, _⟩ _ => ?_
  refine chainUp (valueUp kind _) fun ⟨_, _⟩ _ => ?_
  refine chainUp (popUp _) fun ⟨_, _⟩ _ => ?_
  refine chainUp (popUp _) fun ⟨_, _⟩ _ => ?_
  refine chainUp (popUp _) fun ⟨_, _⟩ _ => ?_
  refine chainUp (popUp _) fun ⟨_, _⟩ _ => ?_
  exact pureUp _ _

private theorem delegationUp (s : Evm fork M) (a : Address) (n : Nat) :
    SimUp (Hit pair) (accessDelegation s a n)
      (fun g => accessDelegation (counter s g) a n) := by
  unfold accessDelegation bindDelegation
  refine sameUp fun code => ?_
  simp only [accessUp, pair]
  cases (if fork ≥ .pectra ∧ !isProtocolVerifier fork a then delegatedAddress fork code
      else none) with
  | none => exact pureUp _ _
  | some _ =>
    refine checkUp (M := M) ?_
    refine sameUp fun _ => ?_
    exact pureUp _ _

-- For large counters the cap does not bind, even though the concrete grant can be smaller.
private def grant (call : CallOperands) : Nat :=
  call.gas.toNat + (if call.value = 0 then 0 else CALL_STIPEND)

-- The gas that the counter grants to the call, with the frame moved to a counter.
private def funded (call : CallOperands) (p : Nat × Evm fork M) (g : Nat) :=
  (grant call, counter p.2 g)

private theorem grantUp (s : Evm fork M) (call : CallOperands) (mem extra : Nat) :
    -- With enough gas, the counter machine grants the full call gas without hitting the cap.
    SimUp (Hit (funded call))
      (do
        let k := messageCallGas fork call.value call.gas.toNat (GasMeter.gasLeft s.gas) mem extra
        let t ← chargeGas s (k.cost + mem)
        return (k.subCall, t))
      (fun g => do
        let k := messageCallGas fork call.value call.gas.toNat g mem extra
        let t ← chargeGas (counter s g) (k.cost + mem)
        return (k.subCall, t)) := by
  intro z ok b
  obtain ⟨t, ht, hz⟩ := bind_ok_iff.mp ok
  obtain ⟨m, _, rfl⟩ := chargeGas_eq_ok_iff_charge.mp ht
  cases hz
  let n := call.gas.toNat
  refine ⟨2 * n + extra + mem + b, fun g hg => ?_⟩
  have cap : min n (maxMessageCallGas (g - mem - extra)) = n := by
    unfold maxMessageCallGas
    omega
  have cost : messageCallGas fork call.value n g mem extra =
      { cost := n + extra, subCall := grant call } := by
    unfold messageCallGas messageCallGasUsing
    dsimp only
    split <;> first | rfl | rw [cap]; rfl
  have pay : chargeGas (counter s g) (n + extra + mem) =
      .ok (counter s (g - (n + extra + mem))) := by
    exact chargeGas_eq_ok_iff_charge.mpr
      ⟨_, ite_eq_right (show ¬g < n + extra + mem by omega), rfl⟩
  refine ⟨_, show g - (n + extra + mem) ≥ b by omega, ?_⟩
  dsimp only
  rw [cost, pay]
  rfl

private theorem payCallUp (s : Evm fork M) (kind : CallKind) (call : CallOperands)
    (mem extra acct : Nat) :
    SimUp (Hit (funded call)) (payCall kind call mem extra acct s)
      (fun g => payCall kind call mem extra acct (counter s g)) := by
  simp only [payCall_eq]
  split
  · refine chainUp (payUp s _) fun t _ => ?_
    refine chainUp (stateUp t _) fun u _ => ?_
    exact grantUp u call 0 0
  · exact grantUp s call mem extra

private theorem skipUp (s : Evm fork M) (lo hi pool : Nat) :
    SimUp StepHit (.next <$> skipCall s lo pool)
      (fun g => .next <$> skipCall (counter s g) hi 0) := by
  apply asStep
  unfold skipCall pushWord
  simp only [bind_assoc]
  refine sameUp fun stack => ?_
  intro z ok b
  cases ok
  exact ⟨b, fun g hg _ => ⟨g + hi, by omega, rfl⟩⟩

private theorem endCallUp (s : Evm fork M) (kind : CallKind) (call : CallOperands)
    (callee : Callee) (lo hi acct expand : Nat) :
    SimUp StepHit (finishCall kind call callee lo acct expand s)
      (fun g => finishCall kind call callee hi acct expand (counter s g)) := by
  dsimp only [finishCall, finishCallUsing, genericCall, callerFrame, recordAccountRead, counter]
  refine branchUp failUp ?_
  refine branchUp (skipUp _ _ _ _) ?_
  refine branchUp (skipUp _ _ _ _) ?_
  intro z ok b
  cases ok
  exact ⟨0, fun _ _ => ⟨_, _, _, rfl⟩⟩

private theorem callUp (s : Evm fork M) (kind : CallKind) :
    SimUp StepHit (callStep kind s) (fun g => callStep kind (counter s g)) := by
  simp only [callStep_eq]
  refine chainUp (operandsUp kind s) fun ⟨call, t⟩ _ => ?_
  simp only [pair, accessUp]
  dsimp +instances only [counter]
  refine branchUp failUp ?_
  refine branchUp failUp ?_
  refine checkUp ?_
  refine keepStep ?_
  refine chainUp (delegationUp (M := M) _ _ _) fun ⟨callee, u⟩ _ => ?_
  refine keepStep ?_
  dsimp only [pair, counter]
  refine chainUp (payCallUp u _ _ _ _ _) fun ⟨lo, v⟩ _ => ?_
  exact endCallUp v kind call callee lo (grant call) _ _

-- The two tables lift together: the first present instruction of each is the same.
omit [GasMeter M] in
private theorem mergeUp {a b : Option (Evm fork M → Except EvmError (Evm fork M))}
    {c d : Option (Evm fork Nat → Except EvmError (Evm fork Nat))}
    (x : Option.Rel LiftsRun a c) (y : Option.Rel LiftsRun b d) :
    Option.Rel LiftsRun (a <|> b) (c <|> d) := by
  cases x with
  | some h => exact .some h
  | none => exact y

private theorem balanceReadUp :
    -- SELFBALANCE reads the current target's balance identically under any gas meter.
    LiftsRun (M := M) (fork := fork)
      (fun s => readFrame OPCODE_SELFBALANCE
        (fun t => (t.state.getAccount t.message.currentTarget).balance)
        (recordAccountRead s s.message.currentTarget))
      (fun s => readFrame OPCODE_SELFBALANCE
        (fun t => (t.state.getAccount t.message.currentTarget).balance)
        (recordAccountRead s s.message.currentTarget)) := by
  intro s
  exact readUp (M := M) (fork := fork)
    (f := fun t => (t.state.getAccount t.message.currentTarget).balance)
    (h := fun t => (t.state.getAccount t.message.currentTarget).balance)
    (fun _ _ => rfl) (recordAccountRead s s.message.currentTarget)

private theorem stackOnlyStep_lifts (op : Op) :
    Option.Rel (LiftsRun (M := M) (fork := fork)) (stackOnlyStep fork op)
      (stackOnlyStep fork op) := by
  cases op
  all_goals simp only [stackOnlyStep]
  all_goals (try split) <;> simp only [Option.rel_some_some, Option.rel_none_none]
  all_goals first
    | with_reducible exact unaryOpUp _ _
    | with_reducible exact binaryUp _ _
    | with_reducible exact ternaryOpUp _ _
    | with_reducible exact expStepUp
    | with_reducible exact keccak256StepUp
    | with_reducible exact popStepUp
    | with_reducible exact pushNUp _
    | with_reducible exact dupNUp _
    | with_reducible exact swapNUp _
    | with_reducible exact dupnStepUp
    | with_reducible exact swapnStepUp
    | with_reducible exact exchangeStepUp

private theorem controlFlowStep_lifts (op : Op) (ok : meterSupported op = true) :
    Option.Rel (LiftsRun (M := M) (fork := fork)) (controlFlowStep op) (controlFlowStep op) := by
  cases op <;> simp only [meterSupported] at ok <;> try contradiction
  all_goals simp only [controlFlowStep]
  all_goals simp only [Option.rel_some_some, Option.rel_none_none]
  all_goals first
    | with_reducible exact stopStepUp
    | with_reducible exact jumpStepUp
    | with_reducible exact jumpiStepUp
    | with_reducible exact jumpdestStepUp
    | with_reducible exact readUp fun _ _ => rfl

private theorem memoryDataStep_lifts (op : Op) :
    Option.Rel (LiftsRun (M := M) (fork := fork)) (memoryDataStep op) (memoryDataStep op) := by
  cases op
  all_goals simp only [memoryDataStep]
  all_goals simp only [Option.rel_some_some, Option.rel_none_none]
  all_goals first
    | with_reducible exact mloadStepUp
    | with_reducible exact mstoreStepUp
    | with_reducible exact mstore8StepUp
    | with_reducible exact mcopyStepUp
    | with_reducible exact calldataloadStepUp
    | with_reducible exact returndatacopyStepUp
    | with_reducible exact readUp fun _ _ => rfl
    | intro s; exact copyToMemoryUp _ _ s

private theorem returnOpStep_lifts (op : Op) :
    Option.Rel (LiftsRun (M := M) (fork := fork)) (returnOpStep fork op)
      (returnOpStep fork op) := by
  cases op
  all_goals simp only [returnOpStep]
  all_goals (try split) <;> simp only [Option.rel_some_some, Option.rel_none_none]
  all_goals first
    | with_reducible exact returnUp
    | with_reducible exact revertUp

private theorem environmentStep_lifts (op : Op) :
    Option.Rel (LiftsRun (M := M) (fork := fork)) (environmentStep fork op)
      (environmentStep fork op) := by
  cases op
  all_goals simp only [environmentStep]
  all_goals (try split) <;> simp only [Option.rel_some_some, Option.rel_none_none]
  all_goals first
    | with_reducible exact blockhashStepUp
    | with_reducible exact blobhashStepUp _
    | with_reducible exact readUp fun _ _ => rfl
    | with_reducible exact numberUp fun _ _ => rfl

private theorem accountStep_lifts (op : Op) :
    Option.Rel (LiftsRun (M := M) (fork := fork)) (accountStep fork op) (accountStep fork op) := by
  cases op
  all_goals simp only [accountStep]
  all_goals (try split) <;> simp only [Option.rel_some_some, Option.rel_none_none]
  all_goals first
    | with_reducible exact balanceStepUp
    | with_reducible exact balanceReadUp
    | with_reducible exact extcodesizeStepUp
    | with_reducible exact extcodecopyStepUp
    | with_reducible exact extcodehashStepUp

private theorem storageStep_lifts (op : Op) :
    Option.Rel (LiftsRun (M := M) (fork := fork)) (storageStep op) (storageStep op) := by
  cases op
  all_goals simp only [storageStep]
  all_goals simp only [Option.rel_some_some, Option.rel_none_none]
  all_goals first
    | with_reducible exact sloadStepUp
    | with_reducible exact sstoreUp

private theorem transientStorageStep_lifts (op : Op) :
    Option.Rel (LiftsRun (M := M) (fork := fork)) (transientStorageStep fork op)
      (transientStorageStep fork op) := by
  cases op
  all_goals simp only [transientStorageStep]
  all_goals (try split) <;> simp only [Option.rel_some_some, Option.rel_none_none]
  all_goals first
    | with_reducible exact tloadStepUp
    | with_reducible exact tstoreStepUp
    | with_reducible exact vouchStepUp

private theorem logOpStep_lifts (op : Op) :
    Option.Rel (LiftsRun (M := M) (fork := fork)) (logOpStep op) (logOpStep op) := by
  cases op
  all_goals simp only [logOpStep]
  all_goals simp only [Option.rel_some_some, Option.rel_none_none]
  all_goals first
    | with_reducible exact logStepUp _

private theorem selfdestructOpStep_lifts (op : Op) :
    Option.Rel (LiftsRun (M := M) (fork := fork)) (selfdestructOpStep fork op)
      (selfdestructOpStep fork op) := by
  cases op
  all_goals simp only [selfdestructOpStep]
  all_goals simp only [Option.rel_some_some, Option.rel_none_none]
  all_goals first
    | with_reducible exact destroyUp

-- Before Hegotá no opcode of a frame transaction has an instruction.
private theorem frameStep_lifts (early : fork < .hegota) (op : Op) :
    Option.Rel (LiftsRun (M := M) (fork := fork)) (frameStep fork op) (frameStep fork op) := by
  have late : ¬.hegota ≤ fork := fun hg => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le early hg)
  simp only [frameStep, late, ↓reduceIte, Option.rel_none_none]

private theorem setselfdelegateStepUp :
    LiftsRun (M := M) (setselfdelegateStep fork) (setselfdelegateStep fork) := by
  intro s
  unfold setselfdelegateStep
  dsimp only [counter]
  by_cases h : s.message.isStatic = true <;> simp only [h, Bool.false_eq_true, ↓reduceIte]
  · exact failUp
  refine chainUp (popUp _) fun ⟨_, _⟩ _ => ?_
  dsimp only [pair]
  refine paidUp fun t => ?_
  dsimp only [counter]
  refine sameUp fun _ => ?_
  refine branchUp failUp ?_
  refine branchUp failUp ?_
  refine chainUp (payUp (M := M) _ _) fun _ _ => ?_
  exact doneUp _

private theorem setselfdelegateOpStep_lifts (op : Op) :
    Option.Rel (LiftsRun (M := M) (fork := fork)) (setselfdelegateOpStep fork op)
      (setselfdelegateOpStep fork op) := by
  cases op <;> simp only [setselfdelegateOpStep, Option.rel_some_some, Option.rel_none_none]
  exact setselfdelegateStepUp

private theorem dispatchUp {op : Op} (early : fork < .hegota) (ok : meterSupported op = true)
    (since : op.since ≤ fork) (ordinary : callKindOf op = none) :
    ∃ l r, instruction (Meter := M) fork op = some l ∧
      instruction (Meter := Nat) fork op = some r ∧ LiftsRun l r := by
  have both : Option.Rel (LiftsRun (M := M)) (instruction fork op) (instruction fork op) :=
    mergeUp (stackOnlyStep_lifts op) <|
    mergeUp (controlFlowStep_lifts op ok) <|
    mergeUp (memoryDataStep_lifts op) <|
    mergeUp (returnOpStep_lifts op) <|
    mergeUp (environmentStep_lifts op) <|
    mergeUp (accountStep_lifts op) <|
    mergeUp (storageStep_lifts op) <|
    mergeUp (transientStorageStep_lifts op) <|
    mergeUp (logOpStep_lifts op) <|
    mergeUp (selfdestructOpStep_lifts op) <|
    mergeUp (frameStep_lifts early op)
    (setselfdelegateOpStep_lifts op)
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp
    (instruction_isSome_of_meterSupported ok ordinary since)
  rw [hr] at both
  cases hl : instruction (Meter := M) fork op with
  | none => rw [hl] at both; cases both
  | some l => rw [hl] at both; exact ⟨l, r, rfl, hr, Option.rel_some_some.mp both⟩

-- Two small counter runs suffice: GAS pushes zero with two units and one with three.
omit [GasMeter M] in
private theorem gasAt {s : Evm fork M} (running : s.running = true)
    (inside : s.pc < s.code.size) (dec : Op.ofByte fork s.code[s.pc] = some .gas)
    (room : s.stack.val.length ≠ STACK_LIMIT) (n : Nat) (hn : 2 ≤ n) :
    ∃ z, step fork (counter s n) = .ok (.next z) ∧ z.running = true ∧
      z.stack.val.head? = some (BitVec.ofNat 256 (n - 2)) := by
  rw [step_of_instruction (evm := counter s n) inside dec instruction_gas fun _ => rfl]
  have enough : ¬n < OPCODE_GAS := Nat.not_lt.mpr hn
  simp only [readFrame, chargeGas, GasMeter.charge, GasMeter.gasLeft, counter, enough,
    ↓reduceIte, bind, Except.bind, pushWord, Stack.push, room, ↓reduceDIte,
    pure, Except.pure, Functor.map, Except.map]
  exact ⟨_, rfl, running, rfl⟩

omit [GasMeter M] in
private theorem gasForces {s : Evm fork M} {g : Nat} (mono : GasMono (counter s g))
    {n : Nat} (le : n ≤ g) {z : Evm fork Nat}
    (stepOk : step fork (counter s n) = .ok (.next z)) (run : z.running = true) :
    step fork (counter s g) = .ok (.next (addGas (g - n) z)) := by
  have eq : counter s g = addGas (g - n) (counter s n) := by
    simp only [addGas, counter, Nat.add_sub_of_le le]
  rcases mono _ _ eq with (⟨_, he⟩ | ⟨t, ht, stopped, _⟩) | ⟨t, ht, h⟩
  · rw [stepOk] at he; cases he
  · rw [stepOk] at ht; cases ht; rw [run] at stopped; cases stopped
  · rw [stepOk] at ht; cases ht; exact h

private theorem gasImpossible {s : Evm fork M} (running : s.running = true)
    (inside : s.pc < s.code.size) (dec : Op.ofByte fork s.code[s.pc] = some .gas)
    {r : StepResult fork M} (ok : step fork s = .ok r)
    {g : Nat} (large : 3 ≤ g) (mono : GasMono (counter s g)) : False := by
  have room : s.stack.val.length ≠ STACK_LIMIT := by
    intro full
    rw [step_of_instruction inside dec instruction_gas fun _ => rfl] at ok
    cases hp : GasMeter.charge s.gas OPCODE_GAS <;>
      simp only [readFrame, chargeGas, hp, bind, Except.bind, pushWord, Stack.push, full,
        ↓reduceDIte, pure, Except.pure, Functor.map, Except.map, reduceCtorEq] at ok
  obtain ⟨a, ha, ra, xa⟩ := gasAt running inside dec room 2 (by decide)
  obtain ⟨b, hb, rb, xb⟩ := gasAt running inside dec room 3 (by decide)
  have he := (gasForces mono (by omega) ha ra).symm.trans (gasForces mono large hb rb)
  have heads : a.stack.val.head? = b.stack.val.head? :=
    congrArg (fun t => t.stack.val.head?) (StepResult.next.inj (Except.ok.inj he))
  rw [xa, xb] at heads
  exact absurd heads (by decide)

private theorem ordinaryUp {s : Evm fork M} {op : Op}
    (inside : s.pc < s.code.size) (dec : Op.ofByte fork s.code[s.pc] = some op)
    {l : Evm fork M → Except EvmError (Evm fork M)}
    {r : Evm fork Nat → Except EvmError (Evm fork Nat)}
    (dl : instruction fork op = some l) (dr : instruction fork op = some r)
    (admitted : s.message.txEnv.pure = true → op.pureAdmitted = true)
    (sim : SimUp FrameHit (l s) (fun g => r (counter s g))) :
    SimUp StepHit (step fork s) (fun g => step fork (counter s g)) := by
  have hi : ∀ g, step fork (counter s g) = .next <$> r (counter s g) :=
    fun g => step_of_instruction (evm := counter s g) inside dec dr admitted
  rw [step_of_instruction inside dec dl admitted]
  simp only [hi]
  exact asStep sim

private theorem stepUp (early : fork < .hegota) {s : Evm fork M} (running : s.running = true)
    {g : Nat} (ready : MeterReady (counter s g))
    (large : 3 ≤ g) (mono : GasMono (counter s g)) :
    SimUp StepHit (step fork s) (fun n => step fork (counter s n)) := by
  by_cases inside : s.pc < s.code.size
  · cases dec : Op.ofByte fork s.code[s.pc] with
    | none => rw [step_of_ofByte_eq_none inside dec]; exact failUp
    | some op =>
      -- A pure context fails on an opcode that it does not admit.
      by_cases impure : s.message.txEnv.pure = true ∧ op.pureAdmitted = false
      · have fails : step fork s = .error (.impureInstruction s.code[s.pc]) := by
          simp only [step, stepWith, inside, ↓reduceDIte, dec, impure.1, impure.2, Bool.not_false,
            Bool.and_self, ite_true]
          rfl
        rw [fails]
        exact failUp
      have admitted : s.message.txEnv.pure = true → op.pureAdmitted = true := fun hpure => by
        cases hadm : op.pureAdmitted
        · exact absurd ⟨hpure, hadm⟩ impure
        · rfl
      have pos : s.pc ∈ opcodePositions s.code :=
        (ready.2.2.1 running).resolve_left (Nat.not_le_of_lt inside)
      have atPc : Op.ofByte fork (byteAtOrZero s.code s.pc) = some op := by
        simpa only [byteAtOrZero, inside, ↓reduceDIte] using dec
      have since := since_le_of_ofByte_eq_some dec
      rcases meterSupported_of_supportedCode ready.1 pos atPc with ok | rfl | ⟨rfl, _⟩
      · cases call : callKindOf op with
        | some kind =>
          have hi : ∀ n, step fork (counter s n) = callStep kind (counter s n) :=
            fun n => step_of_callKindOf (evm := counter s n) inside dec call admitted
          rw [step_of_callKindOf inside dec call admitted]
          simp only [hi]
          exact callUp s kind
        | none =>
          obtain ⟨l, r, hl, hr, sim⟩ := dispatchUp (M := M) early ok since call
          exact ordinaryUp inside dec hl hr admitted (sim s)
      · -- TXPARAM comes from Hegotá.
        simp only [Op.since] at since
        exact absurd (Nat.lt_of_lt_of_le early since) (Nat.lt_irrefl _)
      · intro r ok
        exact (gasImpossible running inside dec ok large mono).elim
  · have past := Nat.le_of_not_lt inside
    have hi : ∀ n, step fork (counter s n) = .next <$> stopStep (counter s n) :=
      fun n => step_of_size_le (evm := counter s n) past
    rw [step_of_size_le past]
    simp only [hi]
    exact asStep (stopStepUp s)

variable {Q : TransactionState → ByteArray → Substate → Prop}

-- A counter frame that stopped, meeting `Q` with no error, or that is stuck.
private def Post (Q : TransactionState → ByteArray → Substate → Prop) (z : Evm fork Nat) :=
  (z.running = false ∧ (z.error = none → Q z.state z.output z.substate)) ∨ Stuck z

-- Keep a counter trace for arbitrarily large budgets at each point of the concrete run.
private def Traces (Q : TransactionState → ByteArray → Substate → Prop) (s : Evm fork M) :=
  ∀ b, ∃ g ≥ b, MeterReady (counter s g) ∧
    ∃ z, Reaches (StepG fork) (counter s g) z ∧ Post Q z

omit [GasMeter M] in
private theorem traceMono {s : Evm fork M} (running : s.running = true) (tr : Traces Q s) :
    ∃ g ≥ 3, MeterReady (counter s g) ∧ GasMono (counter s g) := by
  obtain ⟨g, hg, ready, z, reach, post⟩ := tr 3
  refine ⟨g, hg, ready, ?_⟩
  cases reach with
  | step h _ => exact h.2
  | refl =>
    rcases post with ⟨stop, _⟩ | stuck
    · exact absurd running (by rw [show s.running = false from stop]; decide)
    · exact fun k t h => .inl (stuck.2 k t h)

private theorem noChild (early : fork < .hegota) {s : Evm fork M} (running : s.running = true)
    (tr : Traces Q s) {a m k}
    (child : step fork s = .ok (.child a m k)) : False := by
  obtain ⟨g, hg, ready, mono⟩ := traceMono running tr
  obtain ⟨c, hc⟩ := stepUp early running ready hg mono _ child 0
  obtain ⟨n, hn, _, z, reach, post⟩ := tr c
  obtain ⟨t, msg, resume, he⟩ := hc n hn
  dsimp only at he
  cases reach with
  | step h _ =>
    cases h.1 with
    | next _ hs => rw [he] at hs; cases hs
    | halt _ hs _ => rw [he] at hs; cases hs
  | refl =>
    rcases post with ⟨stop, _⟩ | stuck
    · exact absurd running (by rw [show s.running = false from stop]; decide)
    · rcases stuck.2 0 (counter s n) rfl with ⟨_, e⟩ | ⟨_, e, _⟩ <;> rw [he] at e <;> cases e

-- The step under the meter cannot be stuck when its result is live.
--
-- The counter step is deterministic, so the rest of the counter run follows it.
private theorem traceNext (early : fork < .hegota) {s t : Evm fork M} (running : s.running = true)
    (tr : Traces Q s) (next : step fork s = .ok (.next t))
    (live : Live t) : Traces Q t := by
  intro b
  obtain ⟨g, hg, ready, mono⟩ := traceMono running tr
  obtain ⟨c, hc⟩ := stepUp early running ready hg mono _ next b
  obtain ⟨n, hn, scan, z, reach, post⟩ := tr c
  obtain ⟨u, hu, he⟩ := hc n hn live
  dsimp only at he
  have hs : Step fork (counter s n) (counter t u) := .next running he
  refine ⟨u, hu, (step_meterReady hs scan).1, z, ?_, post⟩
  cases reach with
  | step h tail => exact hs.deterministic h.1 ▸ tail
  | refl =>
    rcases post with ⟨stop, _⟩ | stuck
    · exact absurd running (by rw [show s.running = false from stop]; decide)
    · rcases stuck.2 0 (counter s n) rfl with ⟨_, e⟩ | ⟨v, e, stopped, err⟩
      · rw [he] at e; cases e
      · rw [he] at e; cases e
        rcases live with run | ok
        · exact absurd run (by rw [show t.running = false from stopped]; decide)
        · exact (err ok).elim

variable [LawfulGasMeter M] {bound : Nat} {runChild : MessageRunner fork M bound}

-- Follow the loop under the meter.
--
-- Only a step to a next frame calls for the induction hypothesis.
private theorem runUp (early : fork < .hegota) {s after : Evm fork M}
    {within : GasMeter.gasHeld s.gas ≤ bound}
    (tr : Traces Q s)
    (run : runFrame (step fork) (step_decreases fork) bound runChild s within = .ok after)
    (ok : after.error = none) :
    after.running = false ∧ Q after.state after.output after.substate := by
  generalize h : measure s = n
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    cases running : s.running with
    | false =>
      rw [runFrame_of_running_eq_false running] at run
      cases run
      obtain ⟨g, _, _, z, reach, post⟩ := tr 0
      have eq := reach.eq_of_stopped (fun h => h.1.running) running
      subst z
      rcases post with ⟨_, good⟩ | stuck
      · exact ⟨running, good ok⟩
      · exact absurd (running.symm.trans stuck.1) (by decide)
    | true =>
      cases hs : step fork s with
      | error e =>
        cases ha : e.aborts with
        | true => rw [runFrame_of_step_eq_abort running hs ha] at run; cases run
        | false => rw [runFrame_of_step_eq_error running hs ha] at run; cases run; cases ok
      | ok r =>
        cases r with
        | child => exact (noChild early running tr hs).elim
        | next t =>
          rw [runFrame_of_step_eq_next running hs] at run
          have live : Live t := by
            cases ht : t.running with
            | true => exact .inl ht
            | false => rw [runFrame_of_running_eq_false ht] at run; cases run; exact .inr ok
          have lower : measure t < measure s := step_decreases fork running hs
          exact ih _ (h ▸ lower) (traceNext early running tr hs live) run rfl

/-- A gas-monotone counter specification of a frame that sends no message carries to any meter.

The meter must be lawful, and the code must pass the meter-support scan.

When the run of the frame ends with no error, the frame has stopped and meets the postcondition. -/
theorem runFrame_of_hoareG {code : ByteArray} {B : Nat}
    {message : Message fork} {state : TransactionState} {substate : Substate}
    {meter : M} {after : Evm fork M}
    -- The fork is before Hegotá, whose APPROVE spends the reservoir that one counter lacks.
    (early : fork < .hegota)
    -- The gas held by the frame fits the run bound.
    (within : GasMeter.gasHeld meter ≤ bound)
    -- The code passes the meter-support scan.
    (supported : SupportedCode code = true)
    -- The message runs `code`.
    (hcode : message.code = code)
    -- From `B` gas upward, a counter run from the start stops, and meets `Q` if it has no error.
    --
    -- Or it gets stuck.
    (spec : ∀ g, B ≤ g → HoareG fork (At code message 0 [] .empty g state substate .empty)
      fun z => (z.running = false ∧ (z.error = none → Q z.state z.output z.substate)) ∨ Stuck z)
    -- The frame run under `M` ends in `after`.
    (run : runFrame (step fork) (step_decreases fork) bound runChild
      (startFrame message state substate meter) within = .ok after)
    -- The frame ends with no error.
    (ok : after.error = none) :
    -- The frame has stopped, and its final state, output and substate meet `Q`.
    after.running = false ∧ Q after.state after.output after.substate := by
  subst code
  refine runUp early ?_ run ok
  intro b
  let g := B + b
  have start : At message.code message 0 [] .empty g state substate .empty
      (counter (startFrame message state substate meter) g) :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hs, flags, pos, _, pool⟩ :=
    start.ready supported (zero_boundary _) (start_of_supportedCode supported)
  exact ⟨g, Nat.le_add_left _ _, ⟨hs, flags, fun _ => pos, pool⟩,
    spec g (Nat.le_add_right _ _) _ start⟩

end EthLib.Execution.Evm.Logic
