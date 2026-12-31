module

public import EthLib.Execution.Proofs.Evm.CodeKept
public import EthLib.Execution.Proofs.Evm.Logic.GasMonoCode
public import EthLib.Execution.Proofs.Evm.Logic.LessGas
public import EthLib.Execution.Proofs.Evm.Logic.MeterReach

/-!
# Proofs: frame safety under any lawful gas meter

A gas-monotone counter specification on supported code carries to any lawful gas meter.

From Hegotá, the code must exclude frame transaction opcodes.

Each successful step under the meter is matched by a counter step for every large enough budget.

So a step under any meter keeps the counter at an opcode position, or past the end of the code.
-/

@[expose] public section

namespace EthLib.Execution.Evm.Logic

open EthLib.Base (Address Bytes32 Fork U256 bind_ok_iff byteAtOrZero)
open EthLib.Execution.State
open GasCosts

variable {fork : Fork} {M : Type}
variable {α β γ δ : Type}

/-- The frame with its meter replaced by a counter of `g` gas.

The twelve other fields stay unchanged. -/
def asCounter (s : Evm fork M) (g : Nat) : Evm fork Nat :=
  { pc := s.pc, stack := s.stack, memory := s.memory, code := s.code,
    validJumpDestinations := s.validJumpDestinations, gas := g, running := s.running,
    message := s.message, output := s.output, returnData := s.returnData,
    state := s.state, substate := s.substate, error := s.error }

/-- A frame moved to a counter is a running frame of a code when its fields match.

The counter holds exactly the named gas. -/
@[simp]
theorem at_asCounter
    -- Take the fields that the running frame names.
    {code : ByteArray} {message : Message fork} {pc : Nat} {stack : List U256}
    {memory : ByteArray} {gas : Nat} {state : TransactionState} {substate : Substate}
    {returnData : ByteArray}
    -- Take a frame `s` under any meter, and a counter of `g` gas.
    {s : Evm fork M} {g : Nat} :
    -- The moved frame is the running frame with these fields exactly when the following hold.
    At code message pc stack memory gas state substate returnData (asCounter s g) ↔
      -- The code, its jump destinations and the message match.
      s.code = code ∧ s.validJumpDestinations = validJumpDestinations code ∧
        s.message = message ∧
        -- The program asCounter, the stack and the memory match.
        s.pc = pc ∧ s.stack.val = stack ∧ s.memory = memory ∧
        -- The counter holds the named gas.
        g = gas ∧
        -- The frame runs, with no error and an empty output.
        s.running = true ∧ s.error = none ∧ s.output = .empty ∧
        -- The state, the substate and the return data match.
        s.state = state ∧ s.substate = substate ∧ s.returnData = returnData :=
  Iff.rfl

-- A result with its frame moved to a counter of `g` gas.
private def pair {A : Type} (p : A × Evm fork M) (g : Nat) := (p.1, asCounter p.2 g)

-- Any requested lower bound on the remaining counter can be met by funding the input.
private def SimUp (P : α → Nat → Except EvmError β → Prop) (x : Except EvmError α)
    (y : Nat → Except EvmError β) : Prop :=
  ∀ a, x = .ok a → ∀ b, ∃ c : Nat, ∀ g ≥ c, P a b (y g)

-- The counter side succeeds with some counter of at least `b`, mapped by `f`.
private def Hit (f : α → Nat → β) (x : α) (b : Nat) (y : Except EvmError β) : Prop :=
  ∃ g ≥ b, y = .ok (f x g)

-- A successful run can cross a running frame, or finish in a frame with no error or with data.
private def Live (s : Evm fork M) : Prop :=
  s.running = true ∨ s.error = none ∨ s.output ≠ .empty

-- A live frame under the meter has a counter frame with at least `b` gas.
private def FrameHit (s : Evm fork M) (b : Nat) (y : Except EvmError (Evm fork Nat)) : Prop :=
  Live s → Hit asCounter s b y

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
    SimUp FrameHit (pure x) (fun g => pure (asCounter x g)) := by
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
    SimUp (Hit pair) (popWord s) (fun g => popWord (asCounter s g)) := by
  unfold popWord
  refine sameUp fun p => ?_
  exact pureUp _ _

private theorem pushUp (s : Evm fork M) (x : U256) :
    SimUp (Hit asCounter) (pushWord s x) (fun g => pushWord (asCounter s g) x) := by
  unfold pushWord
  refine sameUp fun st => ?_
  exact pureUp _ _

variable [GasMeter M]

private theorem payUp (s : Evm fork M) (n : Nat) :
    SimUp (Hit asCounter) (chargeGas s n) (fun g => chargeGas (asCounter s g) n) := by
  intro z ok b
  obtain ⟨m, _, rfl⟩ := chargeGas_eq_ok_iff_charge.mp ok
  refine ⟨n + b, fun g hg => ⟨g - n, by omega, ?_⟩⟩
  exact chargeGas_eq_ok_iff_charge.mpr ⟨g - n, ite_eq_right (show ¬g < n by omega), rfl⟩

-- A continuation may mention the frame before the charge as well as the one after it.
private theorem paidUp {P : γ → Nat → Except EvmError δ → Prop} {s : Evm fork M} {n : Nat}
    {l : Evm fork M → Except EvmError γ} {r : Nat → Evm fork Nat → Except EvmError δ}
    (rest : ∀ t, SimUp P (l t) (fun g => r (g + n) (asCounter t g))) :
    SimUp P (chargeGas s n >>= l) (fun g => chargeGas (asCounter s g) n >>= r g) := by
  intro z ok b
  obtain ⟨t, ht, hz⟩ := bind_ok_iff.mp ok
  obtain ⟨m, _, rfl⟩ := chargeGas_eq_ok_iff_charge.mp ht
  obtain ⟨c, hc⟩ := rest _ z hz b
  refine ⟨c + n, fun g hg => ?_⟩
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (show n ≤ g by omega)
  rw [Nat.add_comm n u]
  have he : chargeGas (asCounter s (u + n)) n = .ok (asCounter s u) := by
    apply chargeGas_eq_ok_iff_charge.mpr
    refine ⟨u, (ite_eq_right (show ¬u + n < n by omega)).trans ?_, rfl⟩
    exact congrArg Except.ok (Nat.add_sub_cancel u n)
  dsimp only
  rw [he]
  exact hc u (by omega)

private theorem memoryUp (s : Evm fork M) (n : Nat) (rs : List (U256 × U256)) :
    SimUp (Hit asCounter) (chargeGasAndMemory s n rs)
      (fun g => chargeGasAndMemory (asCounter s g) n rs) := by
  dsimp only [chargeGasAndMemory, asCounter]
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
  ∀ s, SimUp FrameHit (l s) (fun g => r (asCounter s g))

private theorem binaryUp (n : Nat) (f : U256 → U256 → U256) :
    LiftsRun (fork := fork) (M := M) (binaryOp n f) (binaryOp n f) := by
  intro s; unfold binaryOp; lift_chain

omit [GasMeter M] in
private theorem topicsUp (s : Evm fork M) (n : Nat) :
    SimUp (Hit pair) (popTopics s n) (fun g => popTopics (asCounter s g) n) := by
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
    accessAddress (asCounter s g) a = pair (accessAddress s a) g := by
  unfold accessAddress
  split <;> rfl

omit [GasMeter M] in
private theorem accessKeyUp (s : Evm fork M) (g : Nat) (a : Address) (k : Bytes32) :
    accessStorageKey (asCounter s g) a k = pair (accessStorageKey s a k) g := by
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
  dsimp only [asCounter]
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
  dsimp only [asCounter]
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
  dsimp only [asCounter]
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
  dsimp only [asCounter]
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
  dsimp only [asCounter]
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
  dsimp only [asCounter, pair]
  split <;> lift_chain

private theorem jumpiStepUp :
    LiftsRun (fork := fork) (M := M) jumpiStep jumpiStep := by
  intro s
  unfold jumpiStep; lift_chain
  dsimp only [asCounter, pair]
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
      (fun g => copyToMemory n data (asCounter s g)) := by
  unfold copyToMemory; lift_chain

private theorem returndatacopyStepUp :
    LiftsRun (fork := fork) (M := M) returndatacopyStep returndatacopyStep := by
  intro s
  unfold returndatacopyStep
  refine chainUp (popUp _) fun ⟨_, _⟩ _ => ?_
  refine chainUp (popUp _) fun ⟨_, _⟩ _ => ?_
  refine chainUp (popUp _) fun ⟨_, _⟩ _ => ?_
  dsimp only [asCounter, pair]
  refine chainUp (payUp _ _) fun _ _ => ?_
  dsimp only [asCounter, pair]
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
  dsimp only [asCounter, pair]
  split <;> lift_chain

private theorem vouchStepUp :
    LiftsRun (fork := fork) (M := M) vouchStep vouchStep := by
  intro s
  unfold vouchStep; lift_chain
  dsimp only [asCounter, pair]
  split <;> lift_chain

private theorem logStepUp (n : Nat) :
    LiftsRun (fork := fork) (M := M) (logStep n) (logStep n) := by
  intro s
  unfold logStep
  refine chainUp (popUp _) fun ⟨_, _⟩ _ => ?_
  refine chainUp (popUp _) fun ⟨_, _⟩ _ => ?_
  refine chainUp (topicsUp _ _) fun ⟨_, _⟩ _ => ?_
  refine chainUp (memoryUp _ _ _) fun _ _ => ?_
  dsimp only [asCounter, pair]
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
  dsimp only [asCounter, pair]
  refine chainUp (payUp (M := M) _ _) fun _ _ => ?_
  refine chainUp (pushUp _ _) fun _ _ => ?_
  exact doneUp _

private theorem readUp {n : Nat} {f : Evm fork M → U256} {h : Evm fork Nat → U256}
    (eq : ∀ s g, h (asCounter s g) = f s) :
    LiftsRun (readFrame n f) (readFrame n h) := by
  intro s
  unfold readFrame
  refine chainUp (payUp s _) fun t _ => ?_
  simp only [eq]
  refine chainUp (pushUp _ _) fun _ _ => ?_
  exact doneUp _

private theorem numberUp {n : Nat} {f : Evm fork M → Nat} {h : Evm fork Nat → Nat}
    (eq : ∀ s g, h (asCounter s g) = f s) :
    LiftsRun (readNumber n f) (readNumber n h) := by
  intro s
  simp only [readNumber, eq]
  split
  · exact readUp (f := fun _ => BitVec.ofNat 256 (f s)) (fun _ _ => rfl) s
  · intro z ok
    obtain ⟨_, _, bad⟩ := bind_ok_iff.mp ok
    cases bad

private theorem outputUp (s : Evm fork M) :
    SimUp (Hit asCounter) (haltWithOutput s) (fun g => haltWithOutput (asCounter s g)) := by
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
    SimUp (Hit asCounter) (chargeStateGas s n) (fun g => chargeStateGas (asCounter s g) n) := by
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
    SimUp P (checkGas s n >>= x) (fun g => checkGas (asCounter s g) n >>= y g) := by
  intro z ok b
  obtain ⟨⟨⟩, _, hz⟩ := bind_ok_iff.mp ok
  obtain ⟨c, hc⟩ := rest z hz b
  refine ⟨c + n, fun g hg => ?_⟩
  have h : ¬(fork ≥ .glamsterdam ∧ GasMeter.gasLeft (asCounter s g).gas < n) :=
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
  · rcases live with h | h | h <;> first | cases h | exact absurd rfl h
  · obtain ⟨g, hg, rfl⟩ := hr live
    exact ⟨g, hg, rfl⟩

omit [GasMeter M] in
private theorem recordUp (s : Evm fork M) (g : Nat) (a : Address) (k : Bytes32) :
    recordStorageRead (asCounter s g) a k = asCounter (recordStorageRead s a k) g := rfl

-- One counter refills nothing, and a refill for a slot changes only its meter and frame state.
private theorem refillSlotUp (s : Evm fork M) (g : Nat) (a : Address) (k : Bytes32) (n : Nat) :
    refillSlotStateGas (asCounter s g) a k n = asCounter (refillSlotStateGas s a k n) g := by
  unfold refillSlotStateGas
  dsimp only [asCounter]
  cases s.message.txEnv.frame with
  | none => rfl
  | some view => dsimp only; split <;> rfl

-- A charge of state gas for a slot lifts as the charge of state gas does.
private theorem slotUp (s : Evm fork M) (a : Address) (k : Bytes32) (n : Nat) :
    SimUp (Hit asCounter) (chargeSlotStateGas s a k n)
      (fun g => chargeSlotStateGas (asCounter s g) a k n) := by
  unfold chargeSlotStateGas
  refine chainUp (stateUp s n) fun t _ => ?_
  dsimp only [asCounter]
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
  dsimp only [asCounter]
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
  dsimp only [asCounter]
  refine chainUp (payUp (M := M) _ _) fun _ _ => ?_
  refine chainUp (slotUp _ _ _ _) fun _ _ => ?_
  dsimp only [asCounter]
  split <;> try exact failUp
  refine sameUp fun _ => ?_
  exact doneUp _

omit [GasMeter M] in
private theorem finishUp (a : Address) (n : Nat) :
    LiftsRun (M := M) (finishSelfdestruct fork a n) (finishSelfdestruct fork a n) := by
  intro s
  dsimp only [finishSelfdestruct, asCounter]
  split <;> try exact failUp
  refine sameUp fun _ => ?_
  exact doneUp _

private theorem destroyUp :
    LiftsRun (M := M) (selfdestructStep fork) (selfdestructStep fork) := by
  intro s
  dsimp only [selfdestructStep, asCounter]
  by_cases h : fork ≥ .glamsterdam ∧ s.message.isStatic <;> simp only [h, ↓reduceIte]
  · exact failUp
  refine chainUp (popUp _) fun ⟨_, _⟩ _ => ?_
  simp only [pair, accessUp]
  refine checkUp ?_
  refine keepFrame ?_
  refine paidUp fun _ => ?_
  dsimp +instances only [recordAccountRead, asCounter]
  refine chainUp (stateUp (M := M) _ _) fun _ _ => ?_
  exact finishUp _ _ _

-- A child request need only be recognized, not executed by the counter machine.
private def StepHit (r : StepResult fork M) (b : Nat)
    (y : Except EvmError (StepResult fork Nat)) : Prop :=
  match r with
  | .next t => Live t → ∃ g ≥ b, y = .ok (.next (asCounter t g))
  | .child .. => ∃ s m k, y = .ok (.child s m k)

private theorem keepStep {s : Evm fork M} {t : Nat → Evm fork Nat}
    {x : Except EvmError (StepResult fork M)} {y : Nat → Except EvmError (StepResult fork Nat)}
    (rest : SimUp StepHit x y) :
    SimUp StepHit (keepReads s .next x) (fun g => keepReads (t g) .next (y g)) := by
  refine keepUp (fun _ _ _ live => ?_) (fun z b r hr u => ?_) rest
  · rcases live with h | h | h <;> first | cases h | exact absurd rfl h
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
    SimUp (Hit pair) (popCallValue kind s) (fun g => popCallValue kind (asCounter s g)) := by
  unfold popCallValue
  split
  · exact popUp _
  · exact pureUp _ _

omit [GasMeter M] in
private theorem operandsUp (kind : CallKind) (s : Evm fork M) :
    SimUp (Hit pair) (popCallOperands kind s)
      (fun g => popCallOperands kind (asCounter s g)) := by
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
      (fun g => accessDelegation (asCounter s g) a n) := by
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
  (grant call, asCounter p.2 g)

private theorem grantUp (s : Evm fork M) (call : CallOperands) (mem extra : Nat) :
    -- With enough gas, the counter machine grants the full call gas without hitting the cap.
    SimUp (Hit (funded call))
      (do
        let k := messageCallGas fork call.value call.gas.toNat (GasMeter.gasLeft s.gas) mem extra
        let t ← chargeGas s (k.cost + mem)
        return (k.subCall, t))
      (fun g => do
        let k := messageCallGas fork call.value call.gas.toNat g mem extra
        let t ← chargeGas (asCounter s g) (k.cost + mem)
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
  have pay : chargeGas (asCounter s g) (n + extra + mem) =
      .ok (asCounter s (g - (n + extra + mem))) := by
    exact chargeGas_eq_ok_iff_charge.mpr
      ⟨_, ite_eq_right (show ¬g < n + extra + mem by omega), rfl⟩
  refine ⟨_, show g - (n + extra + mem) ≥ b by omega, ?_⟩
  dsimp only
  rw [cost, pay]
  rfl

private theorem payCallUp (s : Evm fork M) (kind : CallKind) (call : CallOperands)
    (mem extra acct : Nat) :
    SimUp (Hit (funded call)) (payCall kind call mem extra acct s)
      (fun g => payCall kind call mem extra acct (asCounter s g)) := by
  simp only [payCall_eq]
  split
  · refine chainUp (payUp s _) fun t _ => ?_
    refine chainUp (stateUp t _) fun u _ => ?_
    exact grantUp u call 0 0
  · exact grantUp s call mem extra

private theorem skipUp (s : Evm fork M) (lo hi pool : Nat) :
    SimUp StepHit (.next <$> skipCall s lo pool)
      (fun g => .next <$> skipCall (asCounter s g) hi 0) := by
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
      (fun g => finishCall kind call callee hi acct expand (asCounter s g)) := by
  dsimp only [finishCall, finishCallUsing, genericCall, callerFrame, recordAccountRead, asCounter]
  refine branchUp failUp ?_
  refine branchUp (skipUp _ _ _ _) ?_
  refine branchUp (skipUp _ _ _ _) ?_
  intro z ok b
  cases ok
  exact ⟨0, fun _ _ => ⟨_, _, _, rfl⟩⟩

private theorem callUp (s : Evm fork M) (kind : CallKind) :
    SimUp StepHit (callStep kind s) (fun g => callStep kind (asCounter s g)) := by
  simp only [callStep_eq]
  refine chainUp (operandsUp kind s) fun ⟨call, t⟩ _ => ?_
  simp only [pair, accessUp]
  dsimp +instances only [asCounter]
  refine branchUp failUp ?_
  refine branchUp failUp ?_
  refine checkUp ?_
  refine keepStep ?_
  refine chainUp (delegationUp (M := M) _ _ _) fun ⟨callee, u⟩ _ => ?_
  refine keepStep ?_
  dsimp only [pair, asCounter]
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

-- An absent frame instruction is absent under both meters.
private theorem frameStep_lifts {op : Op} (absent : frameStep (Meter := M) fork op = none) :
    Option.Rel (LiftsRun (M := M) (fork := fork)) (frameStep fork op) (frameStep fork op) := by
  have absent' : frameStep (Meter := Nat) fork op = none := by
    revert absent; unfold frameStep; split <;> cases op <;> simp
  simp only [absent, absent', Option.rel_none_none]

private theorem setselfdelegateStepUp :
    LiftsRun (M := M) (setselfdelegateStep fork) (setselfdelegateStep fork) := by
  intro s
  unfold setselfdelegateStep
  dsimp only [asCounter]
  by_cases h : s.message.isStatic = true <;> simp only [h, Bool.false_eq_true, ↓reduceIte]
  · exact failUp
  refine chainUp (popUp _) fun ⟨_, _⟩ _ => ?_
  dsimp only [pair]
  refine paidUp fun t => ?_
  dsimp only [asCounter]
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

private theorem dispatchUp {op : Op} (noFrame : frameStep (Meter := M) fork op = none)
    (ok : meterSupported op = true)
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
    mergeUp (frameStep_lifts noFrame)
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
    ∃ z, step fork (asCounter s n) = .ok (.next z) ∧ z.running = true ∧
      z.stack.val.head? = some (BitVec.ofNat 256 (n - 2)) := by
  rw [step_of_instruction (evm := asCounter s n) inside dec instruction_gas fun _ => rfl]
  have enough : ¬n < OPCODE_GAS := Nat.not_lt.mpr hn
  simp only [readFrame, chargeGas, GasMeter.charge, GasMeter.gasLeft, asCounter, enough,
    ↓reduceIte, bind, Except.bind, pushWord, Stack.push, room, ↓reduceDIte,
    pure, Except.pure, Functor.map, Except.map]
  exact ⟨_, rfl, running, rfl⟩

omit [GasMeter M] in
private theorem gasForces {s : Evm fork M} {g : Nat} (mono : GasMono (asCounter s g))
    {n : Nat} (le : n ≤ g) {z : Evm fork Nat}
    (stepOk : step fork (asCounter s n) = .ok (.next z)) (run : z.running = true) :
    step fork (asCounter s g) = .ok (.next (addGas (g - n) z)) := by
  have eq : asCounter s g = addGas (g - n) (asCounter s n) := by
    simp only [addGas, asCounter, Nat.add_sub_of_le le]
  rcases mono _ _ eq with (⟨_, he⟩ | ⟨t, ht, stopped, _⟩) | ⟨t, ht, h⟩
  · rw [stepOk] at he; cases he
  · rw [stepOk] at ht; cases ht; rw [run] at stopped; cases stopped
  · rw [stepOk] at ht; cases ht; exact h

private theorem gasImpossible {s : Evm fork M} (running : s.running = true)
    (inside : s.pc < s.code.size) (dec : Op.ofByte fork s.code[s.pc] = some .gas)
    {r : StepResult fork M} (ok : step fork s = .ok r)
    {g : Nat} (large : 3 ≤ g) (mono : GasMono (asCounter s g)) : False := by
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
    -- The program counter is inside the code, at a byte that decodes to `op`.
    (inside : s.pc < s.code.size) (dec : Op.ofByte fork s.code[s.pc] = some op)
    {l : Evm fork M → Except EvmError (Evm fork M)}
    {r : Evm fork Nat → Except EvmError (Evm fork Nat)}
    -- `op` runs as the instruction `l` under the meter and `r` under the counter.
    (dl : instruction fork op = some l) (dr : instruction fork op = some r)
    -- A pure frame admits `op`.
    (admitted : s.message.txEnv.pure = true → op.pureAdmitted = true)
    -- The instruction under the meter simulates it under the counter.
    (sim : SimUp FrameHit (l s) (fun g => r (asCounter s g))) :
    -- So does the step.
    SimUp StepHit (step fork s) (fun g => step fork (asCounter s g)) := by
  have hi : ∀ g, step fork (asCounter s g) = .next <$> r (asCounter s g) :=
    fun g => step_of_instruction (evm := asCounter s g) inside dec dr admitted
  rw [step_of_instruction inside dec dl admitted]
  simp only [hi]
  exact asStep sim

/-- No opcode position dispatches to an instruction of a frame transaction.

A gas-monotone segment can belong to code that reads GAS or calls elsewhere. -/
def NoFrameOps (fork : Fork) (Meter : Type) [GasMeter Meter] (code : ByteArray) : Bool :=
  (opcodePositions code).all fun pc =>
    (Op.decode (byteAtOrZero code pc)).all fun op => (frameStep (Meter := Meter) fork op).isNone

private theorem noFrameOps_of_checked {code : ByteArray}
    (checked : .hegota ≤ fork → GasMonoCode code = true) : NoFrameOps fork M code = true := by
  refine List.all_eq_true.mpr fun pc pos => ?_
  by_cases late : .hegota ≤ fork
  · have mono := List.all_eq_true.mp (checked late) pc pos
    cases hd : Op.decode (byteAtOrZero code pc) with
    | none => rfl
    | some op =>
      rw [hd, Option.all_some] at mono
      rw [Option.all_some, frameStep_of_gasMonoOp mono]
      rfl
  · cases Op.decode (byteAtOrZero code pc) <;> simp [frameStep, late]

private theorem stepUp {s : Evm fork M}
    (checked : NoFrameOps fork M s.code = true) (running : s.running = true)
    {g : Nat} (ready : MeterReady (asCounter s g))
    (large : 3 ≤ g) (mono : GasMono (asCounter s g)) :
    SimUp StepHit (step fork s) (fun n => step fork (asCounter s n)) := by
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
      have noFrame : frameStep (Meter := M) fork op = none := by
        have h := List.all_eq_true.mp checked _ pos
        rw [(Option.filter_eq_some_iff.mp atPc).1, Option.all_some] at h
        exact Option.isNone_iff_eq_none.mp h
      rcases meterSupported_of_supportedCode ready.1 pos atPc with ok | rfl | ⟨rfl, _⟩
      · cases call : callKindOf op with
        | some kind =>
          have hi : ∀ n, step fork (asCounter s n) = callStep kind (asCounter s n) :=
            fun n => step_of_callKindOf (evm := asCounter s n) inside dec call admitted
          rw [step_of_callKindOf inside dec call admitted]
          simp only [hi]
          exact callUp s kind
        | none =>
          obtain ⟨l, r, hl, hr, sim⟩ := dispatchUp noFrame ok since call
          exact ordinaryUp inside dec hl hr admitted (sim s)
      · -- TXPARAM can read the state gas pool, but the code check excludes it.
        simp [frameStep, show .hegota ≤ fork from since] at noFrame
      · intro r ok
        exact (gasImpossible running inside dec ok large mono).elim
  · have past := Nat.le_of_not_lt inside
    have hi : ∀ n, step fork (asCounter s n) = .next <$> stopStep (asCounter s n) :=
      fun n => step_of_size_le (evm := asCounter s n) past
    rw [step_of_size_le past]
    simp only [hi]
    exact asStep (stopStepUp s)

variable {Q R : Evm fork Nat → Prop}

-- A counter frame that stopped and meets `Q`, that is stuck, or that meets `R`.
private def Post (Q R : Evm fork Nat → Prop) (z : Evm fork Nat) :=
  (z.running = false ∧ Q z) ∨ Stuck z ∨ R z

-- Keep a counter trace for arbitrarily large budgets at each point of the concrete run.
private def Traces (Q R : Evm fork Nat → Prop) (s : Evm fork M) :=
  ∀ b, ∃ g ≥ b, MeterReady (asCounter s g) ∧
    ∃ z, Reaches (StepG fork) (asCounter s g) z ∧ Post Q R z

-- From some budget upward, the frame moved to a counter does not meet `R`.
private def Clear (R : Evm fork Nat → Prop) (s : Evm fork M) :=
  ∃ c, ∀ g ≥ c, ¬R (asCounter s g)

-- A clear frame has traces for arbitrarily large budgets that do not start in `R`.
omit [GasMeter M] in
private theorem clearTrace {s : Evm fork M} (tr : Traces Q R s) (clear : Clear R s) (b : Nat) :
    ∃ g ≥ b, ¬R (asCounter s g) ∧ MeterReady (asCounter s g) ∧
      ∃ z, Reaches (StepG fork) (asCounter s g) z ∧ Post Q R z := by
  obtain ⟨c, hc⟩ := clear
  obtain ⟨g, hg, rest⟩ := tr (max b c)
  exact ⟨g, Nat.le_trans (Nat.le_max_left b c) hg,
    hc g (Nat.le_trans (Nat.le_max_right b c) hg), rest⟩

omit [GasMeter M] in
private theorem traceMono {s : Evm fork M} (running : s.running = true) (tr : Traces Q R s)
    (clear : Clear R s) :
    ∃ g ≥ 3, MeterReady (asCounter s g) ∧ GasMono (asCounter s g) := by
  obtain ⟨g, hg, free, ready, z, reach, post⟩ := clearTrace tr clear 3
  refine ⟨g, hg, ready, ?_⟩
  cases reach with
  | step h _ => exact h.2
  | refl =>
    rcases post with ⟨stop, _⟩ | stuck | hit
    · exact absurd running (by rw [show s.running = false from stop]; decide)
    · exact fun k t h => .inl (stuck.2 k t h)
    · exact (free hit).elim

private theorem noChild {s : Evm fork M}
    (checked : NoFrameOps fork M s.code = true) (running : s.running = true)
    (tr : Traces Q R s) (clear : Clear R s) {a m k}
    (child : step fork s = .ok (.child a m k)) : False := by
  obtain ⟨g, hg, ready, mono⟩ := traceMono running tr clear
  obtain ⟨c, hc⟩ := stepUp checked running ready hg mono _ child 0
  obtain ⟨n, hn, free, _, z, reach, post⟩ := clearTrace tr clear c
  obtain ⟨t, msg, resume, he⟩ := hc n hn
  dsimp only at he
  cases reach with
  | step h _ =>
    cases h.1 with
    | next _ hs => rw [he] at hs; cases hs
    | halt _ hs _ => rw [he] at hs; cases hs
  | refl =>
    rcases post with ⟨stop, _⟩ | stuck | hit
    · exact absurd running (by rw [show s.running = false from stop]; decide)
    · rcases stuck.2 0 (asCounter s n) rfl with ⟨_, e⟩ | ⟨_, e, _⟩ <;> rw [he] at e <;> cases e
    · exact (free hit).elim

-- The step under the meter cannot be stuck when its result is live.
--
-- The counter step is deterministic, so the rest of the counter run follows it.
private theorem traceNext {s t : Evm fork M}
    (checked : NoFrameOps fork M s.code = true) (running : s.running = true)
    (tr : Traces Q R s) (clear : Clear R s) (next : step fork s = .ok (.next t))
    (live : Live t) : Traces Q R t := by
  intro b
  obtain ⟨g, hg, ready, mono⟩ := traceMono running tr clear
  obtain ⟨c, hc⟩ := stepUp checked running ready hg mono _ next b
  obtain ⟨n, hn, free, scan, z, reach, post⟩ := clearTrace tr clear c
  obtain ⟨u, hu, he⟩ := hc n hn live
  dsimp only at he
  have hs : Step fork (asCounter s n) (asCounter t u) := .next running he
  refine ⟨u, hu, (step_meterReady hs scan).1, z, ?_, post⟩
  cases reach with
  | step h tail => exact hs.deterministic h.1 ▸ tail
  | refl =>
    rcases post with ⟨stop, _⟩ | stuck | hit
    · exact absurd running (by rw [show s.running = false from stop]; decide)
    · rcases stuck.2 0 (asCounter s n) rfl with ⟨_, e⟩ | ⟨v, e, stopped, err, empty⟩
      · rw [he] at e; cases e
      · rw [he] at e; cases e
        rcases live with run | ok | data
        · exact absurd run (by rw [show t.running = false from stopped]; decide)
        · exact (err ok).elim
        · exact (data empty).elim
    · exact (free hit).elim

variable [LawfulGasMeter M] {bound : Nat} {runChild : MessageRunner fork M bound}

-- Follow the loop under the meter, and stop at the first frame that meets `R` for large budgets.
--
-- Only a step to a next frame calls for the induction hypothesis.
private theorem runUntil {s after : Evm fork M}
    -- From Hegotá the code check excludes the instructions of frame transactions.
    (checked : NoFrameOps fork M s.code = true)
    -- The gas held by the frame fits the run bound.
    {within : GasMeter.gasHeld s.gas ≤ bound}
    -- The frame has counter traces for arbitrarily large budgets.
    (tr : Traces Q R s)
    -- The frame run under `M` ends in `after`.
    (run : runFrame (step fork) (step_decreases fork) bound runChild s within = .ok after) :
    -- The frame has stopped.
    (after.running = false ∧
      -- It halted with an error and an empty output, or it meets `Q` under large counters.
      ((after.error ≠ none ∧ after.output = .empty) ∨ ∀ b, ∃ g ≥ b, Q (asCounter after g))) ∨
    -- Or the run reaches a frame `m` in `R`, and the run from `m` ends in `after`.
    ∃ m, Reaches (Step fork) s m ∧ (∀ b, ∃ g ≥ b, R (asCounter m g)) ∧
      ∃ within', runFrame (step fork) (step_decreases fork) bound runChild m within' =
        .ok after := by
  generalize h : measure s = n
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    by_cases hit : ∀ b, ∃ g ≥ b, R (asCounter s g)
    · exact .inr ⟨s, .refl s, hit, _, run⟩
    -- Otherwise some budget bounds the counters at which `s` meets `R`.
    have clear : Clear R s := Classical.byContradiction fun no =>
      hit fun b => Classical.byContradiction fun none => no ⟨b, fun g hg hr => none ⟨g, hg, hr⟩⟩
    cases running : s.running with
    | false =>
      rw [runFrame_of_running_eq_false running] at run
      cases run
      refine .inl ⟨running, .inr fun b => ?_⟩
      obtain ⟨g, hg, free, _, z, reach, post⟩ := clearTrace tr clear b
      have eq := reach.eq_of_stopped (fun h => h.1.running) running
      subst z
      rcases post with ⟨_, good⟩ | stuck | hit
      · exact ⟨g, hg, good⟩
      · exact absurd (running.symm.trans stuck.1) (by decide)
      · exact (free hit).elim
    | true =>
      cases hs : step fork s with
      | error e =>
        cases ha : e.aborts with
        | true => rw [runFrame_of_step_eq_abort running hs ha] at run; cases run
        | false =>
          -- The frame halts with the error and an empty output.
          rw [runFrame_of_step_eq_error running hs ha] at run
          cases run
          exact .inl ⟨rfl, .inl ⟨nofun, rfl⟩⟩
      | ok r =>
        cases r with
        | child => exact (noChild checked running tr clear hs).elim
        | next t =>
          rw [runFrame_of_step_eq_next running hs] at run
          rcases Classical.em (Live t) with live | dead
          · have lower : measure t < measure s := step_decreases fork running hs
            -- The next frame runs the same code, so the check still holds.
            have same : t.code = s.code := (step_keepsCode hs).1
            rcases ih _ (h ▸ lower) (by rw [same]; exact checked)
                (traceNext checked running tr clear hs live) run rfl with
              done | ⟨m, reach, hitm, rest⟩
            · exact .inl done
            · exact .inr ⟨m, .step (.next running hs) reach, hitm, rest⟩
          · -- The next frame halted with an error and an empty output, so the loop ends there.
            have stopped : t.running = false := by
              cases ht : t.running
              · rfl
              · exact (dead (.inl ht)).elim
            rw [runFrame_of_running_eq_false stopped] at run
            cases run
            exact .inl ⟨stopped, .inl ⟨fun ok => dead (.inr (.inl ok)),
              Classical.byContradiction fun data => dead (.inr (.inr data))⟩⟩

/-- A successful run satisfies the gas-monotone specification of its remaining steps. -/
theorem runFrame_of_specG {P : Evm fork Nat → Prop} {s after : Evm fork M}
    -- The code excludes frame instructions but can contain GAS and calls outside these steps.
    (checked : NoFrameOps fork M s.code = true)
    -- The gas held by the frame fits the run bound.
    {within : GasMeter.gasHeld s.gas ≤ bound}
    -- The precondition holds under arbitrarily large counters.
    (pre : ∀ b, ∃ g ≥ b, MeterReady (asCounter s g) ∧ P (asCounter s g))
    -- The counter run from the precondition stops and meets `Q`.
    (spec : SpecG fork P Q)
    -- The interpreter returns this frame under the actual meter.
    (run : runFrame (step fork) (step_decreases fork) bound runChild s within = .ok after)
    -- The frame has no error.
    (ok : after.error = none) :
    -- The same frame meets `Q` under arbitrarily large counters.
    ∀ b, ∃ g ≥ b, Q (asCounter after g) := by
  have traces : Traces Q (fun _ => False) s := by
    intro b
    obtain ⟨g, hg, ready, hp⟩ := pre b
    obtain ⟨z, steps, post⟩ := spec _ hp
    exact ⟨g, hg, ready, z, steps, .inl post⟩
  rcases runUntil checked traces run with ⟨_, failed | good⟩ | ⟨_, _, impossible, _⟩
  · exact (failed.1 ok).elim
  · exact good
  · obtain ⟨_, _, h⟩ := impossible 0
    exact h.elim

/-- A gas-monotone counter triple carries to any lawful meter, up to a point `R`.

The run under the meter stops, or it passes a frame in `R`.

A stopped run halted with an error and an empty output, or it meets `Q` as a counter frame.

Before it stops or reaches that point, the frame runs no GAS and sends no message. -/
theorem runFrame_of_hoareG_stops {P : Evm fork Nat → Prop} {s after : Evm fork M}
    -- From Hegotá the code passes the gas monotonicity check; only its frame opcode ban is used.
    --
    -- APPROVE spends and TXPARAM reads the state gas pool of a frame, which one counter lacks.
    (checked : .hegota ≤ fork → GasMonoCode s.code = true)
    -- The gas held by the frame fits the run bound.
    {within : GasMeter.gasHeld s.gas ≤ bound}
    -- Under counters of arbitrarily large gas, the frame is ready for the meter and meets `P`.
    (pre : ∀ b, ∃ g ≥ b, MeterReady (asCounter s g) ∧ P (asCounter s g))
    -- From `P`, a counter run stops and meets `Q`.
    --
    -- Or it gets stuck, or it reaches a frame that meets `R`.
    (spec : HoareG fork P fun z => (z.running = false ∧ Q z) ∨ Stuck z ∨ R z)
    -- The frame run under `M` ends in `after`.
    (run : runFrame (step fork) (step_decreases fork) bound runChild s within = .ok after) :
    -- The frame has stopped.
    (after.running = false ∧
      -- It halted with an error and an empty output, or it meets `Q` under large counters.
      ((after.error ≠ none ∧ after.output = .empty) ∨ ∀ b, ∃ g ≥ b, Q (asCounter after g))) ∨
    -- Or the run reaches a frame `m` that meets `R` under counters of arbitrarily large gas.
    --
    -- The run from `m` ends in `after`.
    ∃ m, Reaches (Step fork) s m ∧ (∀ b, ∃ g ≥ b, R (asCounter m g)) ∧
      ∃ within', runFrame (step fork) (step_decreases fork) bound runChild m within' =
        .ok after := by
  refine runUntil (noFrameOps_of_checked checked) (fun b => ?_) run
  obtain ⟨g, hg, ready, hp⟩ := pre b
  exact ⟨g, hg, ready, spec _ hp⟩

/-- A gas-monotone counter triple carries to any lawful meter, up to a point `R`.

The run under the meter stops, meeting `Q` when it has no error, or it passes a frame in `R`.

Before it stops or reaches that point, the frame runs no GAS and sends no message. -/
theorem runFrame_of_hoareG_until {P : Evm fork Nat → Prop} {s after : Evm fork M}
    -- From Hegotá the code passes the gas monotonicity check; only its frame opcode ban is used.
    --
    -- APPROVE spends and TXPARAM reads the state gas pool of a frame, which one counter lacks.
    (checked : .hegota ≤ fork → GasMonoCode s.code = true)
    -- The gas held by the frame fits the run bound.
    {within : GasMeter.gasHeld s.gas ≤ bound}
    -- Under counters of arbitrarily large gas, the frame is ready for the meter and meets `P`.
    (pre : ∀ b, ∃ g ≥ b, MeterReady (asCounter s g) ∧ P (asCounter s g))
    -- From `P`, a counter run stops, and meets `Q` if it has no error.
    --
    -- Or it gets stuck, or it reaches a frame that meets `R`.
    (spec : HoareG fork P fun z =>
      (z.running = false ∧ (z.error = none → Q z)) ∨ Stuck z ∨ R z)
    -- The frame run under `M` ends in `after`.
    (run : runFrame (step fork) (step_decreases fork) bound runChild s within = .ok after) :
    -- The frame has stopped, and with no error it meets `Q` under arbitrarily large counters.
    (after.running = false ∧ (after.error = none → ∀ b, ∃ g ≥ b, Q (asCounter after g))) ∨
    -- Or the run reaches a frame `m` that meets `R` under counters of arbitrarily large gas.
    --
    -- The run from `m` ends in `after`.
    ∃ m, Reaches (Step fork) s m ∧ (∀ b, ∃ g ≥ b, R (asCounter m g)) ∧
      ∃ within', runFrame (step fork) (step_decreases fork) bound runChild m within' =
        .ok after := by
  refine (runFrame_of_hoareG_stops (Q := fun z => z.error = none → Q z) checked pre spec
    run).imp_left
    fun ⟨stopped, out⟩ => ⟨stopped, fun ok => ?_⟩
  rcases out with ⟨failed, _⟩ | good
  · exact (failed ok).elim
  · intro b
    obtain ⟨g, hg, hq⟩ := good b
    exact ⟨g, hg, hq ok⟩

/-- A gas-monotone counter specification of a frame that sends no message carries to any meter.

The meter must be lawful and the code must pass the support scan.

From Hegotá, the code must also pass the gas monotonicity check.

When the run of the frame ends with no error, the frame has stopped and meets the postcondition. -/
theorem runFrame_of_hoareG {Q : TransactionState → ByteArray → Substate → Prop}
    {code : ByteArray} {B : Nat}
    {message : Message fork} {state : TransactionState} {substate : Substate}
    {meter : M} {after : Evm fork M}
    -- From Hegotá the code passes the gas monotonicity check; only its frame opcode ban is used.
    --
    -- APPROVE spends and TXPARAM reads the state gas pool of a frame, which one counter lacks.
    (checked : .hegota ≤ fork → GasMonoCode code = true)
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
  -- The start frame under every counter of at least `B` gas, with no point to stop at.
  rcases runFrame_of_hoareG_until checked
      (P := fun z => ∃ g ≥ B, At message.code message 0 [] .empty g state substate .empty z)
      (Q := fun z => Q z.state z.output z.substate) (R := fun _ => False)
      (fun b => by
        have hat : At message.code message 0 [] .empty (B + b) state substate .empty
            (asCounter (startFrame message state substate meter) (B + b)) :=
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        obtain ⟨hs, flags, pos, _, pool⟩ :=
          hat.ready supported (zero_boundary _) (start_of_supportedCode supported)
        exact ⟨B + b, Nat.le_add_left _ _, ⟨hs, flags, fun _ => pos, pool⟩,
          B + b, Nat.le_add_right _ _, hat⟩)
      (fun z ⟨g, hg, hat⟩ => by
        obtain ⟨a, reach, post⟩ := spec g hg z hat
        exact ⟨a, reach, post.imp_right .inl⟩)
      run with ⟨stopped, good⟩ | ⟨_, _, never, _⟩
  · obtain ⟨_, _, hq⟩ := good ok 0
    exact ⟨stopped, hq⟩
  · obtain ⟨_, _, f⟩ := never 0
    exact f.elim

/-! ## Opcode positions under any meter -/

-- A push keeps the counter.
omit [GasMeter M] [LawfulGasMeter M] in
private theorem pc_pushWord {evm after : Evm fork M} {x : U256}
    (h : pushWord evm x = .ok after) : after.pc = evm.pc := by
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  cases h
  rfl

-- A result whose frames go on at the byte after `evm`, and whose waiting frame stays at it.
private def NextAt (evm : Evm fork M) : StepResult fork M → Prop
  | .next after => after.running = true → after.pc = evm.pc + 1
  | .child caller _ resume => caller.pc = evm.pc ∧
      ∀ child after, resume child = .ok after → after.pc = evm.pc + 1

-- A call goes on at the next byte, and so does the frame that resumes from its child.
omit [LawfulGasMeter M] in
private theorem callStep_pc {kind : CallKind} {evm : Evm fork M} {result : StepResult fork M}
    (h : callStep kind evm = .ok result) :
    NextAt evm result := by
  rw [callStep_eq] at h
  obtain ⟨⟨call, e1⟩, h1, h⟩ := bind_ok_iff.mp h
  have p1 : e1.pc = evm.pc := by rw [popCallOperands_eq_ok h1]
  dsimp only at h
  split at h
  · cases h
  rcases hacc : accessAddress e1 call.address with ⟨access, e2⟩
  have p2 : e2.pc = e1.pc := by
    unfold accessAddress at hacc
    split at hacc <;> cases hacc <;> rfl
  rw [hacc] at h
  dsimp only at h
  -- A pure context fails on a call to an impure callee.
  split at h
  · cases h
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  rcases keepReads_eq_ok_halt h with h | ⟨e, -, -, rfl⟩
  · obtain ⟨⟨callee, e3⟩, h3, h⟩ := bind_ok_iff.mp h
    have p3 : e3.pc = e2.pc := by
      rcases accessDelegation_steps h3 with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · rfl
      · simp only [recordAccountRead, accessAddress]
        split <;> rfl
    rcases keepReads_eq_ok_halt h with h | ⟨e, -, -, rfl⟩
    · obtain ⟨⟨subCall, e4⟩, h4, h⟩ := bind_ok_iff.mp h
      have p4 : e4.pc = e3.pc := by
        rcases payCall_steps h4 with ⟨-, e5, e6, h5, h6, h7, -⟩ | ⟨-, h5, -⟩
        · obtain ⟨_, -, h6⟩ := bind_ok_iff.mp h6
          cases h6
          rw [pc_chargeGas h7, pc_chargeGas h5]
        · exact pc_chargeGas h5
      rcases finishCall_eq_ok h with ⟨-, ⟨after, rfl, -, hs⟩ | ⟨-, -, rfl⟩⟩
      · intro _
        obtain ⟨stack, -, rfl⟩ := skipCall_eq_ok hs
        simp only [advance, refillStateGas, pc_callerFrame, p4, p3, p2, p1]
      · refine ⟨by simp only [pc_callerFrame, p4, p3, p2, p1], fun child after hres => ?_⟩
        obtain ⟨_, hp, h⟩ := bind_ok_iff.mp hres
        cases h
        simp only [advance, pc_pushWord hp]
        rw [incorporateChild_eq]
        split <;> simp only [refillStateGas, pc_callerFrame, p4, p3, p2, p1]
    · intro stopped
      simp [exceptionalHalt] at stopped
  · intro stopped
    simp [exceptionalHalt] at stopped

-- A pop keeps the counter.
omit [GasMeter M] [LawfulGasMeter M] in
private theorem pc_popWord {evm after : Evm fork M} {x : U256}
    (h : popWord evm = .ok (x, after)) : after.pc = evm.pc := by
  obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
  cases h
  rfl

-- A creation goes on at the next byte, and so does the frame that resumes from its child.
omit [LawfulGasMeter M] in
private theorem createStep_pc {kind : CreateKind} {evm : Evm fork M}
    {result : StepResult fork M} (h : createStep kind evm = .ok result) :
    NextAt evm result := by
  obtain ⟨_, _, _, _, e1, e2, e3, e4, paid, _, h1, h2, h3, h4, h5, h⟩ := createStepUsing_steps h
  have p4 : e4.pc = e3.pc := by
    unfold CreateKind.popScheme at h4
    cases kind
    · cases h4
      rfl
    · obtain ⟨⟨_, _⟩, h4', h4⟩ := bind_ok_iff.mp h4
      cases h4
      exact pc_popWord h4'
  have p5 : paid.pc = evm.pc := by
    obtain ⟨_, -, rfl⟩ := chargeGasAndMemory_eq_ok_iff.mp h5
    simp only [p4, pc_popWord h3, pc_popWord h2, pc_popWord h1]
  have h := (genericCreateUsing_eq_ok h).2.2
  unfold launchCreateUsing at h
  dsimp only at h
  split at h
  · obtain ⟨after, hs, rfl⟩ := EthLib.Base.map_ok_iff.mp h
    intro _
    obtain ⟨stack, -, rfl⟩ := skipCall_eq_ok hs
    simp only [advance, recordAccountRead, p5]
  obtain ⟨address, -, h⟩ := bind_ok_iff.mp h
  rcases keepReads_eq_ok_halt h with h | ⟨e, -, -, rfl⟩
  · obtain ⟨f1, hf1, h⟩ := bind_ok_iff.mp h
    obtain ⟨f2, hf2, h⟩ := bind_ok_iff.mp h
    obtain ⟨state, -, h⟩ := bind_ok_iff.mp h
    have q1 : f1.pc = paid.pc := by
      obtain ⟨_, -, hf1⟩ := bind_ok_iff.mp hf1
      cases hf1
      simp only [recordAccountRead, accessAddress]
      split <;> rfl
    have q2 : f2.pc = paid.pc := (pc_chargeGas hf2).trans q1
    split at h
    · cases h
      refine ⟨by simp only [q2, p5], fun child after hres => ?_⟩
      obtain ⟨_, hp, h⟩ := bind_ok_iff.mp hres
      cases h
      simp only [advance, pc_pushWord hp]
      rw [incorporateChild_eq]
      split <;> simp only [refillStateGas, q2, p5]
    · obtain ⟨f3, hf3, h⟩ := bind_ok_iff.mp h
      cases h
      intro _
      simp only [advance, pc_pushWord hf3, refillStateGas, q2, p5]
  · intro stopped
    simp [exceptionalHalt] at stopped

-- A step that goes on at the next byte, which starts an opcode, keeps the frames at opcodes.
omit [GasMeter M] [LawfulGasMeter M] in
private theorem atOpcode_of_next {s : Evm fork M} {result : StepResult fork M}
    (kept : result.KeepsCode s) (pos : s.pc ∈ opcodePositions s.code)
    (next : s.code.size ≤ s.pc + 1 ∨ s.pc + 1 ∈ opcodePositions s.code)
    (pc : NextAt s result) :
    StepResult.Keeps (fun _ after => AtOpcode after) (fun _ _ _ => True) s result := by
  cases result with
  | next after =>
    intro runs
    rw [kept.1, pc runs]
    exact next
  | child caller message resume =>
    refine ⟨fun _ => ?_, fun child after hres _ _ => ?_⟩
    · rw [kept.1, pc.1]
      exact .inr pos
    · rw [(kept.2.2 child after hres).1, pc.2 child after hres]
      exact next

-- A charge for a price and memory keeps the counter.
omit [LawfulGasMeter M] in
private theorem pc_chargeGasAndMemory {evm after : Evm fork M} {cost : Nat}
    {ranges : List (U256 × U256)} (h : chargeGasAndMemory evm cost ranges = .ok after) :
    after.pc = evm.pc := by
  obtain ⟨_, paid, h⟩ := bind_ok_iff.mp h
  cases h
  have kept := pc_chargeGas paid
  exact kept

-- APPROVE halts the frame on every success.
omit [LawfulGasMeter M] in
private theorem approveStep_running {evm after : Evm fork M} (h : approveStep evm = .ok after) :
    after.running = false := by
  simp only [approveStep, available, bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first | (cases h; done) | (obtain rfl := Except.ok.inj h; rfl)

-- An instruction of a frame transaction goes on at the next byte, or halts the frame.
omit [LawfulGasMeter M] in
private theorem frameStep_pc {op : Op} {f : Evm fork M → Except EvmError (Evm fork M)}
    (hf : frameStep fork op = some f) {evm after : Evm fork M} (h : f evm = .ok after) :
    after.running = true → after.pc = evm.pc + 1 := by
  unfold frameStep at hf
  split at hf
  · cases op <;> simp only [Option.some.injEq, reduceCtorEq] at hf <;> subst hf
    case approve =>
      intro runs
      rw [approveStep_running h] at runs
      cases runs
    all_goals intro _
    case txparam =>
      obtain ⟨⟨_, e1⟩, p1, h⟩ := bind_ok_iff.mp h
      obtain ⟨_, p2, h⟩ := bind_ok_iff.mp h
      obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
      obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
      obtain ⟨_, p3, h⟩ := bind_ok_iff.mp h
      cases h
      simp only [advance, pc_pushWord p3, pc_chargeGas p2, pc_popWord p1]
    case framedataload =>
      obtain ⟨⟨_, e1⟩, p1, h⟩ := bind_ok_iff.mp h
      obtain ⟨⟨_, e2⟩, p2, h⟩ := bind_ok_iff.mp h
      obtain ⟨_, p3, h⟩ := bind_ok_iff.mp h
      obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
      obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
      obtain ⟨_, p4, h⟩ := bind_ok_iff.mp h
      cases h
      simp only [advance, pc_pushWord p4, pc_chargeGas p3, pc_popWord p2, pc_popWord p1]
    case frameparam =>
      obtain ⟨⟨_, e1⟩, p1, h⟩ := bind_ok_iff.mp h
      obtain ⟨⟨_, e2⟩, p2, h⟩ := bind_ok_iff.mp h
      obtain ⟨_, p3, h⟩ := bind_ok_iff.mp h
      obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
      obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
      obtain ⟨_, p4, h⟩ := bind_ok_iff.mp h
      cases h
      simp only [advance, pc_pushWord p4, pc_chargeGas p3, pc_popWord p2, pc_popWord p1]
    case framedatacopy =>
      obtain ⟨⟨_, e1⟩, p1, h⟩ := bind_ok_iff.mp h
      obtain ⟨⟨_, e2⟩, p2, h⟩ := bind_ok_iff.mp h
      obtain ⟨⟨_, e3⟩, p3, h⟩ := bind_ok_iff.mp h
      obtain ⟨⟨_, e4⟩, p4, h⟩ := bind_ok_iff.mp h
      obtain ⟨_, p5, h⟩ := bind_ok_iff.mp h
      obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
      obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
      cases h
      simp only [advance, pc_chargeGasAndMemory p5, pc_popWord p4, pc_popWord p3, pc_popWord p2,
        pc_popWord p1]
    case hasclaim =>
      obtain ⟨⟨_, e1⟩, p1, h⟩ := bind_ok_iff.mp h
      obtain ⟨⟨_, e2⟩, p2, h⟩ := bind_ok_iff.mp h
      obtain ⟨⟨_, e3⟩, p3, h⟩ := bind_ok_iff.mp h
      obtain ⟨_, p4, h⟩ := bind_ok_iff.mp h
      obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
      obtain ⟨_, p5, h⟩ := bind_ok_iff.mp h
      cases h
      simp only [advance, pc_pushWord p5, pc_chargeGasAndMemory p4, pc_popWord p3, pc_popWord p2,
        pc_popWord p1]
  · cases hf

/-- A step under any meter keeps the counter at an opcode position, or past the end of the code.

The frame must have the jump destinations of its code.

The frame that waits for a child, and each frame that resumes from it, are such frames too. -/
theorem step_atOpcode {s : Evm fork M} {result : StepResult fork M}
    -- The frame has the jump destinations of its code, and its counter is at an opcode position.
    (flags : s.validJumpDestinations = validJumpDestinations s.code) (at_ : AtOpcode s)
    -- The frame runs, and the step gives the result `result`.
    (running : s.running = true) (h : step fork s = .ok result) :
    -- Each frame of the result is at an opcode position.
    StepResult.Keeps (fun _ after => AtOpcode after) (fun _ _ _ => True) s result := by
  have kept := step_keepsCode h
  by_cases inside : s.pc < s.code.size
  · have pos := (at_ running).resolve_left (Nat.not_le_of_lt inside)
    cases dec : Op.ofByte fork s.code[s.pc] with
    | none =>
      rw [step_of_ofByte_eq_none inside dec] at h
      cases h
    | some op =>
      -- A pure context fails on an opcode that it does not admit.
      have admitted := pureAdmitted_of_step_eq_ok inside dec h
      have atPc : Op.ofByte fork (byteAtOrZero s.code s.pc) = some op := by
        simpa only [byteAtOrZero, inside, ↓reduceDIte] using dec
      have hdecode := (Option.filter_eq_some_iff.mp atPc).1
      have since := since_le_of_ofByte_eq_some dec
      -- A call or a creation takes one byte, so it goes on at the start of the next opcode.
      have next : ∀ (plain : op ≠ .dupn ∧ op ≠ .swapn ∧ op ≠ .exchange) (one : opWidth op = 1),
          s.code.size ≤ s.pc + 1 ∨ s.pc + 1 ∈ opcodePositions s.code := by
        intro plain one
        have hn := next_boundary pos
        rwa [nextOpcode_eq hdecode plain, one] at hn
      cases call : callKindOf op with
      | some kind =>
        rw [step_of_callKindOf inside dec call admitted] at h
        have plain : op ≠ .dupn ∧ op ≠ .swapn ∧ op ≠ .exchange ∧ opWidth op = 1 := by
          cases op <;> simp_all [callKindOf, opWidth]
        exact atOpcode_of_next kept pos (next ⟨plain.1, plain.2.1, plain.2.2.1⟩ plain.2.2.2)
          (callStep_pc h)
      | none =>
        by_cases create : op = .create ∨ op = .create2
        · obtain ⟨ckind, hstep⟩ : ∃ ckind, step fork s = createStep ckind s := by
            rcases create with rfl | rfl
            · exact ⟨.create, step_of_messageInstruction inside dec
                (by simp [instruction, stackOnlyStep, controlFlowStep, memoryDataStep,
                  returnOpStep, environmentStep, accountStep, storageStep, transientStorageStep,
                  logOpStep, selfdestructOpStep, frameStep, setselfdelegateOpStep, HOrElse.hOrElse,
                  OrElse.orElse, Option.orElse])
                (by simp [messageInstruction, callInstruction, callInstructionFor,
                  createInstruction, HOrElse.hOrElse, OrElse.orElse, Option.orElse]) admitted⟩
            · simp only [Op.since] at since
              exact ⟨.create2, step_of_messageInstruction inside dec
                (by simp [instruction, stackOnlyStep, controlFlowStep, memoryDataStep,
                  returnOpStep, environmentStep, accountStep, storageStep, transientStorageStep,
                  logOpStep, selfdestructOpStep, frameStep, setselfdelegateOpStep, HOrElse.hOrElse,
                  OrElse.orElse, Option.orElse])
                (by simp [messageInstruction, callInstruction, callInstructionFor,
                  createInstruction, HOrElse.hOrElse, OrElse.orElse, Option.orElse, since])
                admitted⟩
          rw [hstep] at h
          have plain : op ≠ .dupn ∧ op ≠ .swapn ∧ op ≠ .exchange ∧ opWidth op = 1 := by
            rcases create with rfl | rfl <;> simp [opWidth]
          exact atOpcode_of_next kept pos (next ⟨plain.1, plain.2.1, plain.2.2.1⟩ plain.2.2.2)
            (createStep_pc h)
        by_cases gas : op = .gas
        · -- GAS pushes a word and goes on at the next byte.
          subst gas
          rw [step_of_instruction inside dec instruction_gas admitted] at h
          obtain ⟨after, ok, rfl⟩ := EthLib.Base.map_ok_iff.mp h
          intro _
          rw [kept.1]
          obtain ⟨_, paid, ok⟩ := bind_ok_iff.mp ok
          obtain ⟨_, pushed, ok⟩ := bind_ok_iff.mp ok
          cases ok
          simpa only [advance, pc_pushWord pushed, pc_chargeGas paid] using
            next (by simp) rfl
        by_cases frameOp : .hegota ≤ fork ∧ (op = .approve ∨ op = .txparam ∨
            op = .framedataload ∨ op = .framedatacopy ∨ op = .frameparam ∨ op = .hasclaim)
        · -- From Hegotá, an instruction of a frame transaction goes on at the next byte or halts.
          obtain ⟨late, which⟩ := frameOp
          obtain ⟨f, hf⟩ : ∃ f, frameStep (Meter := M) fork op = some f := by
            rcases which with rfl | rfl | rfl | rfl | rfl | rfl <;>
              exact ⟨_, by simp only [frameStep, late, ↓reduceIte]; rfl⟩
          have hi : instruction (Meter := M) fork op = some f := by
            rw [← hf]
            rcases which with rfl | rfl | rfl | rfl | rfl | rfl <;>
              simp [instruction, stackOnlyStep, controlFlowStep, memoryDataStep, returnOpStep,
                environmentStep, accountStep, storageStep, transientStorageStep, logOpStep,
                selfdestructOpStep, setselfdelegateOpStep, HOrElse.hOrElse, OrElse.orElse,
                Option.orElse, frameStep, late]
          rw [step_of_instruction inside dec hi admitted] at h
          obtain ⟨after, ok, rfl⟩ := EthLib.Base.map_ok_iff.mp h
          intro runs
          rw [kept.1, frameStep_pc hf ok runs]
          rcases which with rfl | rfl | rfl | rfl | rfl | rfl <;> exact next (by simp) rfl
        · -- Any other opcode runs alike under a counter, which keeps it at an opcode position.
          have supported : meterSupported op = true := by
            cases op <;> simp_all [meterSupported, Op.since]
          have noFrame : frameStep (Meter := M) fork op = none := by
            unfold frameStep
            split
            · cases op <;> simp_all
            · rfl
          obtain ⟨l, r, hl, hr, sim⟩ := dispatchUp noFrame supported since call
          rw [step_of_instruction inside dec hl admitted] at h
          obtain ⟨t, ht, rfl⟩ := EthLib.Base.map_ok_iff.mp h
          intro runs
          obtain ⟨c, hc⟩ := sim s t ht 0
          obtain ⟨u, -, he⟩ := hc c (Nat.le_refl _) (.inl runs)
          obtain ⟨_, _, bridge⟩ := instruction_bridge supported hr
          obtain ⟨⟨code, -, pcs, -, -⟩, -⟩ :=
            (bridge (asCounter s c) (StateGasMeter.start c 0) (Nat.le_refl _)).1.1 _ he
          change t.code = s.code at code
          rw [code]
          rcases pcs runs with hp | hj
          · change t.pc = s.pc + opWidth op at hp
            rw [hp]
            exact landing (low := asCounter s c) pos hdecode hr he
          · change isValidJumpDest s.validJumpDestinations t.pc = true at hj
            rw [flags] at hj
            exact .inr (isValidJumpDest_iff.mp hj).1
  · -- Past the end of its code, the frame stops.
    rw [step_of_size_le (Nat.le_of_not_lt inside)] at h
    cases h
    intro stopped
    simp [advance] at stopped

end EthLib.Execution.Evm.Logic
