module

public import EthLib.Engine.Proofs.Node.Ancestry
public import EthLib.Engine.Proofs.Node.Proposal
public import EthLib.Execution.Proofs.Blocks.Roots
public import EthLib.Execution.Proofs.Blocks.Header
public import EthLib.Consensus.Proofs.ForkChoice.BlockStates
public import EthLib.Consensus.Proofs.ForkChoice.Optimistic
public import EthLib.Consensus.Proofs.ForkChoice.OptimisticInterleave
public import EthLib.Engine.Proofs.Node.LatestValid
import EthLib.Engine.Proofs.Node.Grounded
import EthLib.Consensus.Proofs.Transition.PayloadInputs
import EthLib.Consensus.Proofs.Transition.EpochDecomposition
import EthLib.Consensus.Proofs.Transition.EpochUpdates
import EthLib.Consensus.Proofs.Transition.Execution

/-!
# Invalid payload undo

After an invalid payload reply, the beacon node undoes the import and loses no valid block.
-/

namespace EthLib.Engine.Node

namespace InvalidPayloadUndo


section Part0

open EthLib EthLib.Base EthLib.Engine EthLib.Engine.Node
open EthLib.Execution.Blocks
open EthLib.Execution.Transactions (Transaction encodeTransaction)
open EthLib.Cryptography.Hash (IsCollision)
open EthLib.Cryptography.Hash.Keccak (keccak256)
open EthLib.Cryptography.Kzg (TrustedSetup)
open EthLib.Serialization.Rlp (Codec)

private abbrev AnyBlock := (fork : Fork) × Block fork Transaction

variable {start node later one two : Node} {root hash : Hash32} {version : Nat} {params : Lean.Json}

/-! ## A later node keeps what is settled -/

private theorem Keeps.trans {a b c : Node} (h : Keeps a b) (k : Keeps b c) : Keeps a c :=
  ⟨fun hb ha => k.lookup (h.lookup hb ha) ha, fun hn => h.lookup_eq_none (k.lookup_eq_none hn),
    k.config.trans h.config⟩

private theorem keeps_of_blocks (hb : later.blocks = node.blocks) (hc : later.config =
    node.config) :
    Keeps node later :=
  ⟨fun h _ => by rw [hb]; exact h, fun h => by rw [hb] at h; exact h, hc⟩

/-- The hash is new, or that of a block whose validity is still open. -/
private def Fresh (node : Node) (hash : Hash32) : Prop :=
  ∀ c, node.blocks[hash]? = some c → c.validity.isAccepted = true

private theorem recorded (node : Node) (hash : Hash32) (b : KnownBlock) :
    (node.recordBlock hash b).blocks[hash]? = some b := by
  simp only [Node.recordBlock, Std.TreeMap.getElem?_insert_self]

private theorem keeps_recordBlock {b : KnownBlock} (fresh : Fresh node hash) :
    Keeps node (node.recordBlock hash b) := by
  refine ⟨fun {x c} hc ha => ?_, fun {x} hn => ?_, rfl⟩
  · have hne : x ≠ hash := by
      rintro rfl
      rw [fresh c hc] at ha
      cases ha
    rw [recordBlock_lookup_of_ne _ _ hne]
    exact hc
  · by_cases hne : x = hash
    · subst hne
      rw [recorded] at hn
      cases hn
    · rwa [recordBlock_lookup_of_ne _ _ hne] at hn

/-! ## Why a block is known as invalid -/

/-- The block fails on a chain, by the terminal check of its parent or by its own transition. -/
private def Fails (transition : TransitionConfiguration) (total : Nat) (chain : BlockChain)
    (block : AnyBlock) : Prop :=
  (∃ parent, chain.recent.getLast? = some parent ∧
    passesTerminalCheck transition total parent = false) ∨
  ∃ e, stateTransition chain block.2 false = .error e

private theorem fails_of_invalid {transition : TransitionConfiguration} {total : Nat} {chain :
    BlockChain}
    {checked : CheckedBlock version} {answer : NewPayloadOnChainAnswer}
    (hCheck : checkNewPayload chain.config version params = .ok (.ok checked))
    (h : newPayloadOnChain transition total chain version params = .ok answer)
    (hi : answer.payloadStatus.status = .invalid) :
    Fails transition total chain ⟨checked.fork, checked.block⟩ := by
  cases hL : chain.recent.getLast? with
  | none =>
    simp [newPayloadOnChain, hCheck, hL, bind, Except.bind, pure, Except.pure] at h
    subst h
    cases hi
  | some parent =>
    by_cases hp : parent.header.hash.toOption = some checked.block.header.parentHash
    · cases hT : passesTerminalCheck transition total parent with
      | false => exact .inl ⟨parent, hL, hT⟩
      | true =>
        cases hS : stateTransition chain checked.block false with
        | error e => exact .inr ⟨e, hS⟩
        | ok post =>
          simp [newPayloadOnChain, hCheck, hL, hp, hT, hS, bind, Except.bind, pure,
            Except.pure] at h
          subst h
          cases hi
    · simp [newPayloadOnChain, hCheck, hL, hp, bind, Except.bind, pure, Except.pure] at h
      subst h
      cases hi

/-- The block is the block of a request that passes the checks before execution. -/
private def Asked (config : ChainConfig) (version : Nat) (params : Lean.Json) (block :
    AnyBlock) : Prop :=
  ∃ checked : CheckedBlock version, checkNewPayload config version params = .ok (.ok checked) ∧
    block = ⟨checked.fork, checked.block⟩

/-- An invalid block has an invalid parent, or it failed on its valid parent in an earlier node. -/
private def Blamed (root : Hash32) (node : Node) (block : AnyBlock) : Prop :=
  (∃ c, node.blocks[block.2.header.parentHash]? = some c ∧ c.validity = .invalid) ∨
  ∃ (m : Node) (post : Execution.State.State), Keeps m node ∧ m.transition = node.transition ∧
    m.ValidParents root ∧ m.validPostState block.2.header.parentHash = some post ∧
    Fails m.transition (m.totalDifficulty block.2.header.parentHash)
      (m.chainAt block.2.header.parentHash post) block

private theorem Blamed.keep {block : AnyBlock} (h : Blamed root node block) (k : Keeps node later)
    (ht : later.transition = node.transition) : Blamed root later block := by
  rcases h with ⟨c, hc, hv⟩ | ⟨m, post, hk, hm, rest⟩
  · exact .inl ⟨c, k.lookup hc (by simp [hv, Validity.isAccepted]), hv⟩
  · exact .inr ⟨m, post, Keeps.trans hk k, hm.trans ht.symm, rest⟩

/-- A block ran on its valid parent, in this node or an earlier one, to a state. -/
private def Ran (root : Hash32) (node : Node) (block : AnyBlock) (after :
    Execution.State.State) : Prop :=
  ∃ (m : Node) (post : Execution.State.State), Keeps m node ∧ m.transition = node.transition ∧
    m.ValidParents root ∧ m.validPostState block.2.header.parentHash = some post ∧
    (∀ q, (m.chainAt block.2.header.parentHash post).recent.getLast? = some q →
      passesTerminalCheck m.transition (m.totalDifficulty block.2.header.parentHash) q = true) ∧
    stateTransition (m.chainAt block.2.header.parentHash post) block.2 false = .ok after

private theorem Ran.keep {block : AnyBlock} {after : Execution.State.State} (h : Ran root node
    block after)
    (k : Keeps node later) (ht : later.transition = node.transition) :
    Ran root later block after := by
  obtain ⟨m, post, hk, hm, rest⟩ := h
  exact ⟨m, post, Keeps.trans hk k, hm.trans ht.symm, rest⟩

/-- The valid blocks from one block down to a block of the starting node, each run on its parent. -/
private inductive Grown (root : Hash32) (start node : Node) : List Hash32 → Hash32 → Prop
  | anchor {hash : Hash32} {b : KnownBlock} {post : Execution.State.State} :
    start.blocks[hash]? = some b → b.validity = .valid post → Grown root start node [hash] hash
  | child {l : List Hash32} {hash : Hash32} {b : KnownBlock} {post : Execution.State.State} :
    Grown root start node l b.full.2.header.parentHash → hash ∉ l →
    node.blocks[hash]? = some b → b.validity = .valid post → b.powTotalDifficulty = none →
    (∃ v p, Asked node.config v p b.full) → Ran root node b.full post →
    Grown root start node (hash :: l) hash

private theorem Grown.keep {l : List Hash32} (h : Grown root start node l hash) (k : Keeps node
    later)
    (ht : later.transition = node.transition) : Grown root start later l hash := by
  induction h with
  | anchor hb hv => exact .anchor hb hv
  | child _ fresh hb hv hp asked ran ih =>
    refine .child ih fresh (k.lookup hb (by simp [hv, Validity.isAccepted])) hv hp ?_
      (ran.keep k ht)
    rw [k.config]
    exact asked

/-- Each block of the list is known as valid. -/
private theorem Grown.valid {l : List Hash32} (h : Grown root start node l hash) (k : Keeps
    start node) :
    ∀ x ∈ l, ∃ s, node.validPostState x = some s := by
  induction h with
  | anchor hb hv =>
    intro x hx
    rw [List.mem_singleton] at hx
    subst hx
    exact ⟨_, k.validPostState (validPostState_eq_some_iff.mpr ⟨_, hb, hv⟩)⟩
  | child _ _ hb hv _ _ _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, validPostState_eq_some_iff.mpr ⟨_, hb, hv⟩⟩
    · exact ih x hx

private theorem Grown.nodup {l : List Hash32} (h : Grown root start node l hash) : l.Nodup := by
  induction h with
  | anchor => simp
  | child _ fresh _ _ _ _ _ ih => exact List.nodup_cons.mpr ⟨fresh, ih⟩

/-- What a node remembers of its blocks: where each of the three validities comes from. -/
private structure Sound (root : Hash32) (start node : Node) : Prop where
  base : Keeps start node
  parents : node.ValidParents root
  accepted : ∀ (hash : Hash32) b v p, node.blocks[hash]? = some b → b.validity = .accepted v p →
    Asked node.config v p b.full ∧ node.blocks[b.full.2.header.parentHash]? ≠ none
  invalid : ∀ (hash : Hash32) b, node.blocks[hash]? = some b → b.validity = .invalid →
    (∃ v p, Asked node.config v p b.full) ∧ Blamed root node b.full
  valid : ∀ (hash : Hash32) b post, node.blocks[hash]? = some b → b.validity = .valid post →
    ∃ l, Grown root start node l hash

private theorem Sound.of_blocks (h : Sound root start node) (hb : later.blocks = node.blocks)
    (hc : later.config = node.config) (ht : later.transition = node.transition) :
    Sound root start later := by
  have k := keeps_of_blocks hb hc
  refine ⟨Keeps.trans h.base k, ⟨fun x b post hx hv => ?_⟩, fun x b v p hx hv => ?_,
    fun x b hx hv => ?_, fun x b post hx hv => ?_⟩
  · rw [hb] at hx
    have hs : ∀ y, later.validPostState y = node.validPostState y := fun y => by
      simp only [validPostState, hb]
    simp only [hs]
    exact h.parents.parent x b post hx hv
  · rw [hb] at hx ⊢
    rw [hc]
    exact h.accepted x b v p hx hv
  · rw [hb] at hx
    rw [hc]
    exact ⟨(h.invalid x b hx hv).1, (h.invalid x b hx hv).2.keep k ht⟩
  · rw [hb] at hx
    obtain ⟨l, g⟩ := h.valid x b post hx hv
    exact ⟨l, g.keep k ht⟩

private theorem Sound.recordBlock {b : KnownBlock} (h : Sound root start node) (fresh : Fresh
    -- Premise of the step.
    node hash)
    -- Premise of the step.
    (valid : ∀ post, b.validity = .valid post → b.powTotalDifficulty = none ∧
      (∃ v p, Asked node.config v p b.full) ∧ Ran root node b.full post ∧
        ∃ s, node.validPostState b.full.2.header.parentHash = some s)
    -- Premise of the step.
    (accepted : ∀ v p, b.validity = .accepted v p → Asked node.config v p b.full ∧
      node.blocks[b.full.2.header.parentHash]? ≠ none)
    -- Premise of the step.
    (invalid : b.validity = .invalid →
      (∃ v p, Asked node.config v p b.full) ∧ Blamed root node b.full) :
    -- Conclusion of the step.
    Sound root start (node.recordBlock hash b) := by
  have k : Keeps node (node.recordBlock hash b) := keeps_recordBlock fresh
  refine ⟨Keeps.trans h.base k, ⟨fun x c post hx hv => ?_⟩, fun x c v p hx hv => ?_,
    fun x c hx hv => ?_, fun x c post hx hv => ?_⟩
  · by_cases hne : x = hash
    · subst hne
      rw [recorded] at hx
      cases hx
      obtain ⟨-, -, -, s, hs⟩ := valid post hv
      exact .inl ⟨s, k.validPostState hs⟩
    · rw [recordBlock_lookup_of_ne _ _ hne] at hx
      rcases h.parents.parent x c post hx hv with ⟨s, hs⟩ | hr
      · exact .inl ⟨s, k.validPostState hs⟩
      · exact .inr hr
  · by_cases hne : x = hash
    · subst hne
      rw [recorded] at hx
      cases hx
      exact ⟨(accepted v p hv).1, fun hn => (accepted v p hv).2 (k.lookup_eq_none hn)⟩
    · rw [recordBlock_lookup_of_ne _ _ hne] at hx
      exact ⟨(h.accepted x c v p hx hv).1, fun hn =>
        (h.accepted x c v p hx hv).2 (k.lookup_eq_none hn)⟩
  · by_cases hne : x = hash
    · subst hne
      rw [recorded] at hx
      cases hx
      exact ⟨(invalid hv).1, (invalid hv).2.keep k rfl⟩
    · rw [recordBlock_lookup_of_ne _ _ hne] at hx
      exact ⟨(h.invalid x c hx hv).1, (h.invalid x c hx hv).2.keep k rfl⟩
  · by_cases hne : x = hash
    · subst hne
      rw [recorded] at hx
      cases hx
      obtain ⟨pow, asked, ran, s, hs⟩ := valid post hv
      obtain ⟨q, hq, hqv⟩ := validPostState_eq_some_iff.mp hs
      obtain ⟨l, g⟩ := h.valid _ q s hq hqv
      refine ⟨x :: l, .child (g.keep k rfl) (fun hx => ?_) (recorded _ _ _) hv pow asked
        (ran.keep k rfl)⟩
      obtain ⟨s', hs'⟩ := g.valid h.base x hx
      obtain ⟨d, hd, hdv⟩ := validPostState_eq_some_iff.mp hs'
      have := fresh d hd
      rw [hdv] at this
      cases this
    · rw [recordBlock_lookup_of_ne _ _ hne] at hx
      obtain ⟨l, g⟩ := h.valid x c post hx hv
      exact ⟨l, g.keep k rfl⟩

private theorem Sound.executeOn {block : AnyBlock} {post : Execution.State.State}
    (h : Sound root start node)
    (fresh : Fresh node hash) (asked : Asked node.config version params block)
    (hp : node.validPostState block.2.header.parentHash = some post) :
    Sound root start (node.executeOn hash block post version params).2 := by
  cases hRun : newPayloadOnChain node.transition (node.totalDifficulty block.2.header.parentHash)
      (node.chainAt block.2.header.parentHash post) version params with
  | error e =>
    simp only [Node.executeOn, hRun]
    exact h
  | ok answer =>
    simp only [Node.executeOn, hRun]
    cases hi : answer.imported with
    | some payload =>
      simp only [Node.recordExecution]
      refine h.recordBlock fresh (fun _ hv => ?_) (fun _ _ hv => by cases hv)
        (fun hv => by cases hv)
      cases hv
      obtain ⟨status, reason, imported⟩ := answer
      simp only at hi
      subst hi
      obtain ⟨blk, post'⟩ := payload
      obtain ⟨-, checked', hCheck', hRan, -⟩ := of_newPayloadOnChain_some hRun
      obtain ⟨q, hq, hT⟩ := passesTerminalCheck_of_newPayloadOnChain_some hRun
      obtain ⟨checked, hCheck, rfl⟩ := asked
      cases Except.ok.inj (Except.ok.inj (hCheck.symm.trans hCheck'))
      exact ⟨rfl, ⟨version, params, _, hCheck, rfl⟩, ⟨node, post, Keeps.refl _, rfl,
        h.parents, hp, fun q' hq' => by rw [hq] at hq'; cases hq'; exact hT, hRan⟩, post, hp⟩
    | none =>
      by_cases hs : answer.payloadStatus.status = .invalid
      · simp only [Node.recordExecution, hs, ite_true]
        refine h.recordBlock fresh (fun _ hv => by cases hv) (fun _ _ hv => by cases hv)
          (fun _ => ⟨⟨version, params, asked⟩, .inr ⟨node, post, Keeps.refl _, rfl, h.parents,
            hp, ?_⟩⟩)
        obtain ⟨checked, hCheck, rfl⟩ := asked
        exact fails_of_invalid (chain := node.chainAt _ post) hCheck hRun hs
      · simp only [Node.recordExecution, hs, ite_false]
        exact h

private theorem fresh_of {b : KnownBlock} (hb : node.blocks[hash]? = some b)
    (ha : b.validity.isAccepted = true) : Fresh node hash := by
  intro c hc
  rw [hb] at hc
  cases hc
  exact ha

private theorem Sound.newPayloadOnParent {block : AnyBlock} (h : Sound root start node)
    (fresh : Fresh node hash) (asked : Asked node.config version params block) :
    Sound root start (node.newPayloadOnParent hash block version params).2 := by
  have accept (known : node.blocks[block.2.header.parentHash]? ≠ none) :
      Sound root start (node.recordBlock hash ⟨block, none, .accepted version params⟩) :=
    h.recordBlock fresh (fun _ hv => by cases hv)
      (fun _ _ hv => by cases hv; exact ⟨asked, known⟩) (fun hv => by cases hv)
  cases hp : node.blocks[block.2.header.parentHash]? with
  | none =>
    simp only [Node.newPayloadOnParent, hp]
    exact h
  | some b =>
    obtain ⟨blk, pow, v⟩ := b
    cases v with
    | valid post =>
      by_cases hh : block.2.header.parentHash = node.forkchoice.headBlockHash
      · simp only [Node.newPayloadOnParent, hp, ite_eq_left hh]
        exact h.executeOn fresh asked (validPostState_eq_some_iff.mpr ⟨_, hp, rfl⟩)
      · simp only [Node.newPayloadOnParent, hp, ite_eq_right hh]
        exact accept (by rw [hp]; simp)
    | accepted v' p' =>
      simp only [Node.newPayloadOnParent, hp]
      exact accept (by rw [hp]; simp)
    | invalid =>
      simp only [Node.newPayloadOnParent, hp]
      exact h.recordBlock fresh (fun _ hv => by cases hv) (fun _ _ hv => by cases hv)
        (fun _ => ⟨⟨version, params, asked⟩, .inl ⟨_, hp, rfl⟩⟩)

private theorem Sound.newPayloadStep (h : Sound root start node) :
    Sound root start (node.newPayloadStep version params).2 := by
  cases hCheck : checkNewPayload node.config version params with
  | error e =>
    simp only [Node.newPayloadStep, hCheck]
    exact h
  | ok r =>
    cases r with
    | error q =>
      simp only [Node.newPayloadStep, hCheck]
      exact h
    | ok checked =>
      cases hHash : checked.block.header.hash with
      | error e =>
        simp only [Node.newPayloadStep, hCheck, hHash]
        exact h
      | ok hash =>
        have run (fresh : Fresh node hash) :
            Sound root start (node.newPayloadStep version params).2 := by
          rw [newPayloadStep_of_fresh hCheck hHash fresh]
          exact h.newPayloadOnParent fresh ⟨checked, hCheck, rfl⟩
        cases hk : node.blocks[hash]? with
        | none => exact run fun c hc => by rw [hk] at hc; cases hc
        | some b =>
          obtain ⟨blk, pow, v⟩ := b
          cases v with
          | accepted v' p' => exact run (fresh_of hk rfl)
          | valid post =>
            simp only [Node.newPayloadStep, hCheck, hHash, hk]
            exact h
          | invalid =>
            simp only [Node.newPayloadStep, hCheck, hHash, hk]
            exact h

/-! ## The validation of a chain -/

private theorem validateChain_of_closed {S : List Hash32}
    (hS : ∀ y ∈ S, ∃ c, node.blocks[y]? = some c ∧ c.validity.isAccepted = true ∧
      c.full.2.header.parentHash ∈ S) :
    ∀ fuel x, x ∈ S → node.validateChain fuel x = node := by
  intro fuel
  induction fuel with
  | zero => intro x _; rfl
  | succ fuel ih =>
    intro x hx
    obtain ⟨⟨blk, pow, v⟩, hk, ha, hp⟩ := hS x hx
    cases v with
    | valid post => cases ha
    | invalid => cases ha
    | accepted v' p' =>
      obtain ⟨⟨blk', pow', w⟩, hk', ha', -⟩ := hS _ hp
      cases w with
      | valid post => cases ha'
      | invalid => cases ha'
      | accepted w' q' =>
        simp only at hp hk'
        simp only [Node.validateChain, hk, ih _ hp, hk']

private theorem validateChain_lookup_or_cycle {y : Hash32} {c : KnownBlock}
    (hy : node.blocks[y]? = some c) :
    ∀ fuel x, (node.validateChain fuel x).blocks[y]? = some c ∨
      ∃ S : List Hash32, x ∈ S ∧ y ∈ S ∧ ∀ z ∈ S, z = y ∨ ∃ d, node.blocks[z]? = some d ∧
        d.validity.isAccepted = true ∧ d.full.2.header.parentHash ∈ S := by
  intro fuel
  induction fuel with
  | zero => exact fun _ => .inl hy
  | succ fuel ih =>
    intro x
    by_cases hxy : x = y
    · subst hxy
      exact .inr ⟨[x], List.mem_singleton_self _, List.mem_singleton_self _, fun z hz =>
        .inl (List.mem_singleton.mp hz)⟩
    cases hx : node.blocks[x]? with
    | none => exact .inl (by simp only [Node.validateChain, hx]; exact hy)
    | some b =>
      obtain ⟨blk, pow, v⟩ := b
      cases v with
      | valid post => exact .inl (by simp only [Node.validateChain, hx]; exact hy)
      | invalid => exact .inl (by simp only [Node.validateChain, hx]; exact hy)
      | accepted v' p' =>
        rcases ih blk.2.header.parentHash with hl | ⟨S, hq, hyS, hS⟩
        · have hne : y ≠ x := fun h => hxy h.symm
          refine .inl ?_
          cases hp : (node.validateChain fuel blk.2.header.parentHash).blocks[
              blk.2.header.parentHash]? with
          | none =>
            simp only [Node.validateChain, hx, hp]
            exact hl
          | some q =>
            obtain ⟨blk', pow', w⟩ := q
            cases w with
            | valid post =>
              simp only [Node.validateChain, hx, hp]
              rw [executeOn_lookup_of_ne _ _ _ _ _ hne, hl]
            | invalid =>
              simp only [Node.validateChain, hx, hp]
              rw [recordBlock_lookup_of_ne _ _ hne, hl]
            | accepted w' q' =>
              simp only [Node.validateChain, hx, hp]
              exact hl
        · refine .inr ⟨x :: S, List.mem_cons_self, List.mem_cons_of_mem _ hyS, fun z hz => ?_⟩
          rcases List.mem_cons.mp hz with rfl | hz
          · exact .inr ⟨_, hx, rfl, List.mem_cons_of_mem _ hq⟩
          · rcases hS z hz with h | ⟨d, hd, ha, hp⟩
            · exact .inl h
            · exact .inr ⟨d, hd, ha, List.mem_cons_of_mem _ hp⟩

private theorem validateChain_lookup_accepted {c : KnownBlock} (hk : node.blocks[hash]? = some c)
    (ha : c.validity.isAccepted = true) (fuel : Nat) :
    (node.validateChain fuel c.full.2.header.parentHash).blocks[hash]? = some c := by
  rcases validateChain_lookup_or_cycle hk fuel c.full.2.header.parentHash with
    hl | ⟨S, hp, hS, hClosed⟩
  · exact hl
  · rw [validateChain_of_closed (fun z hz => ?_) fuel _ hp]
    · exact hk
    · rcases hClosed z hz with rfl | h
      · exact ⟨c, hk, ha, hp⟩
      · exact h

private theorem Sound.validateChain (h : Sound root start node) (fuel : Nat) (hash : Hash32) :
    Sound root start (node.validateChain fuel hash) := by
  induction fuel generalizing hash with
  | zero => exact h
  | succ fuel ih =>
    cases hx : node.blocks[hash]? with
    | none =>
      simp only [Node.validateChain, hx]
      exact h
    | some b =>
      obtain ⟨blk, pow, v⟩ := b
      cases v with
      | valid post => simp only [Node.validateChain, hx]; exact h
      | invalid => simp only [Node.validateChain, hx]; exact h
      | accepted v' p' =>
        have h' := ih blk.2.header.parentHash
        have fresh : Fresh (node.validateChain fuel blk.2.header.parentHash) hash :=
          fresh_of (validateChain_lookup_accepted hx rfl fuel) rfl
        have asked : Asked (node.validateChain fuel blk.2.header.parentHash).config v' p' blk := by
          rw [validateChain_config]
          exact (h.accepted hash _ v' p' hx rfl).1
        cases hp : (node.validateChain fuel blk.2.header.parentHash).blocks[
            blk.2.header.parentHash]? with
        | none =>
          simp only [Node.validateChain, hx, hp]
          exact h'
        | some q =>
          obtain ⟨blk', pow', w⟩ := q
          cases w with
          | valid post =>
            simp only [Node.validateChain, hx, hp]
            exact h'.executeOn fresh asked (validPostState_eq_some_iff.mpr ⟨_, hp, rfl⟩)
          | invalid =>
            simp only [Node.validateChain, hx, hp]
            exact h'.recordBlock fresh (fun _ hv => by cases hv) (fun _ _ hv => by cases hv)
              (fun _ => ⟨⟨v', p', asked⟩, .inl ⟨_, hp, rfl⟩⟩)
          | accepted w' q' =>
            simp only [Node.validateChain, hx, hp]
            exact h'

private theorem Sound.validateHead (h : Sound root start node) :
    Sound root start (node.validateHead version params) := by
  cases hp : forkchoiceUpdatedParams version params with
  | error e => simp only [Node.validateHead, hp]; exact h
  | ok r => simp only [Node.validateHead, hp]; exact h.validateChain _ _

/-- An update gives the validated node, up to its forkchoice state and its finalized block. -/
private theorem update_shape (node : Node) (version : Nat) (params : Lean.Json) :
    (node.forkchoiceUpdatedStep version params).2.blocks =
        (node.validateHead version params).blocks ∧
      (node.forkchoiceUpdatedStep version params).2.config =
        (node.validateHead version params).config ∧
      (node.forkchoiceUpdatedStep version params).2.transition =
        (node.validateHead version params).transition := by
  cases hA : (node.validateHead version params).headAccepted version params with
  | true => simp [Node.forkchoiceUpdatedStep, hA]
  | false =>
    cases hS : (node.validateHead version params).appliedForkchoiceState version params <;>
      simp [Node.forkchoiceUpdatedStep, hA, forkchoiceUpdatedOnValidatedHead, hS, applyForkchoice]

private theorem Sound.forkchoiceUpdatedStep (h : Sound root start node) :
    Sound root start (node.forkchoiceUpdatedStep version params).2 :=
  (h.validateHead (version := version) (params := params)).of_blocks
    (update_shape _ _ _).1 (update_shape _ _ _).2.1 (update_shape _ _ _).2.2


private theorem sound_of_ofAnchor {config : ChainConfig} {transition : TransitionConfiguration}
    {anchor : RecentBlock} {post : Execution.State.State} {total : Nat}
    (h : Node.ofAnchor config transition anchor post total = some node) :
    Sound anchor.header.parentHash node node := by
  have shape : ∀ (x : Hash32) b, node.blocks[x]? = some b → b.validity = .valid post := by
    unfold ofAnchor at h
    cases hh : anchor.header.hash with
    | error e => simp [hh, Except.toOption] at h
    | ok y =>
      cases hc : commitsToEmptyBody anchor with
      | false => simp [hh, hc, Except.toOption] at h
      | true =>
        simp only [hh, hc, Except.toOption] at h
        by_cases hp : anchor.fork < .paris
        · by_cases hd : anchor.header.difficulty ≤ total
          · simp only [hp, hd, ↓reduceIte, Option.bind_eq_bind, Option.bind_some,
              Option.pure_def, Option.some.injEq] at h
            subst h
            exact fun x b hb => by cases ByHash.eq_of_getElem?_insert_empty hb; rfl
          · simp [hp, hd] at h
        · simp only [hp, ↓reduceIte, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
            Option.some.injEq] at h
          subst h
          exact fun x b hb => by cases ByHash.eq_of_getElem?_insert_empty hb; rfl
  refine ⟨Keeps.refl _, validParents_of_ofAnchor h, fun x b v p hb hv => ?_, fun x b hb hv => ?_,
    fun x b s hb hv => ⟨[x], .anchor hb hv⟩⟩
  · rw [shape x b hb] at hv; cases hv
  · rw [shape x b hb] at hv; cases hv

private theorem newPayload_transition (node : Node) (version : Nat) (params : Lean.Json) :
    (node.newPayloadStep version params).2.transition = node.transition :=
  (congrArg Node.transition (newPayloadStep_with_blocks node version params) :)

private theorem update_transition (node : Node) (version : Nat) (params : Lean.Json) :
    (node.forkchoiceUpdatedStep version params).2.transition = node.transition :=
  (update_shape node version params).2.2.trans (validateHead_transition node version params)

/-- A build keeps the transition configuration. -/
private theorem storeBuild_transition (node : Node) (builder : Builder) (version : Nat)
    (params : Lean.Json) (id : PayloadId) :
    (node.storeBuild builder version params id).transition = node.transition := by
  cases hI : (node.builds.lookup id).isSome with
  | true => simp only [storeBuild, hI, ite_true]
  | false =>
    cases hP : forkchoiceUpdatedParams version params with
    | error e => simp [storeBuild, hI, hP]
    | ok r =>
      obtain ⟨state, oj⟩ := r
      cases oj with
      | none => simp [storeBuild, hI, hP]
      | some j =>
        cases hA : payloadAttributesOfVersion version j with
        | error e => simp [storeBuild, hI, hP, hA]
        | ok decoded =>
          cases hV : node.validPostState state.headBlockHash with
          | none => simp [storeBuild, hI, hP, hA, hV]
          | some post =>
            cases hB : buildPayloadOnChain (node.chainAt state.headBlockHash post) version decoded
                (builder decoded).1 (builder decoded).2 with
            | error e => simp [storeBuild, hI, hP, hA, hV, hB]
            | ok r => simp [storeBuild, hI, hP, hA, hV, hB]

private theorem Sound.reach (h : Sound root start node) (hc : node.Consistent)
    (hr : Reachable node later) :
    Sound root start later ∧ later.Consistent ∧ later.transition = node.transition := by
  induction hr with
  | refl => exact ⟨h, hc, rfl⟩
  | newPayload version params _ ih =>
    exact ⟨ih.1.newPayloadStep, ih.2.1.newPayloadStep, (newPayload_transition _ _ _).trans ih.2.2⟩
  | forkchoiceUpdated version params _ ih =>
    exact ⟨ih.1.forkchoiceUpdatedStep, ih.2.1.forkchoiceUpdatedStep,
      (update_transition _ _ _).trans ih.2.2⟩
  | @forkchoiceUpdatedBuild n builder version params _ ih =>
    have hs := ih.1.forkchoiceUpdatedStep (version := version) (params := params)
    have hn := ih.2.1.forkchoiceUpdatedStep (version := version) (params := params)
    have ht := (update_transition n version params).trans ih.2.2
    rcases hA : n.forkchoiceUpdatedStep version params with ⟨answer, next⟩
    rw [hA] at hs hn ht
    cases answer with
    | error e =>
      simp only [forkchoiceUpdatedBuildStep, hA]
      exact ⟨hs, hn, ht⟩
    | ok r =>
      obtain ⟨status, oid⟩ := r
      cases oid with
      | none =>
        simp only [forkchoiceUpdatedBuildStep, hA]
        exact ⟨hs, hn, ht⟩
      | some id =>
        simp only [forkchoiceUpdatedBuildStep, hA]
        obtain ⟨hb, hc, -⟩ := storeBuild_keeps next builder version params id
        have hT := storeBuild_transition next builder version params id
        exact ⟨hs.of_blocks hb hc hT, fun x b hx => hn x b (by rw [← hb]; exact hx),
          hT.trans ht⟩
  | getPayload setup version id _ ih => exact ih
  | adoptCustody columns _ ih => exact ⟨ih.1.of_blocks rfl rfl rfl, ih.2.1, ih.2.2⟩

/-! ## One hash, one block -/

private theorem checked_shape {config : ChainConfig} {checked : CheckedBlock version}
    -- Premise of the step.
    (h : checkNewPayload config version params = .ok (.ok checked)) :
    -- Conclusion of the step.
    config.activeFork checked.block.header.number checked.block.header.timestamp.toNat =
        some checked.fork ∧
      -- Conclusion of the step.
      checked.block.ommers = [] ∧
      -- Conclusion of the step.
      transactionsRoot checked.block.transactions = .ok checked.block.header.transactionsRoot ∧
      -- Conclusion of the step.
      ∀ hf, withdrawalsRoot (checked.block.withdrawals hf) =
        .ok (checked.block.header.withdrawalsRoot hf) := by
  obtain ⟨⟨any, amsterdam, hashes, beaconRoot, requests⟩, hDecode, -⟩ :=
    bind_ok_iff.mp (show _ = Except.ok _ from (by unfold checkNewPayload at h; exact h))
  obtain ⟨hActive, -, payload, beacon, lists, accessList, slot, hAt, -, -, -, -, hBlock, -⟩ :=
    of_checkNewPayload_ok hDecode h
  have hCommon := Json.AnyPayload.atFork_common hAt
  obtain ⟨hNumber, hTime⟩ := ExecutionPayload.toBlock_number_timestamp hBlock
  refine ⟨by rw [hNumber, hTime, hCommon.1, hCommon.2.1]; exact hActive,
    (ExecutionPayload.toBlock_shape hBlock).2.1, ?_⟩
  have pure_ok {ε α : Type} {x y : α} : (pure x : Except ε α) = .ok y ↔ x = y := by
    simp [pure, Except.pure]
  simp only [ExecutionPayload.toBlock, ExecutionPayload.toBlockUnchecked,
    ExecutionPayload.toHeader, bind_ok_iff, pure_ok, mapError_ok_iff] at hBlock
  obtain ⟨_, ⟨txs, hTxs, r, hRoot, _, -, _, ⟨wr, hW, rfl⟩, rfl⟩, _, -, hEq⟩ := hBlock
  rw [← hEq]
  refine ⟨transactionsRoot_eq_ok_iff.mpr ⟨_, (encode_of_decodeTransactions hTxs).1, hRoot⟩,
    fun hf => ?_⟩
  exact mapError_ok_iff.mp (Since.sequence_eq_ok_iff.mp hW hf)

/-- Two headers with one encoding have the same number and the same time. -/
private theorem number_time {f g : Fork} {a : Header f} {b : Header g} {bytes : ByteArray}
    (ha : Codec.encode a = .ok bytes) (hb : Codec.encode b = .ok bytes) :
    a.number = b.number ∧ a.timestamp = b.timestamp := by
  have same : Codec.toItem a = Codec.toItem b :=
    EthLib.Serialization.Rlp.encode_injective _ _ bytes ha hb
  rw [Header.toItem_eq, Header.toItem_eq] at same
  injection same with same
  simp only [List.cons_append, List.cons.injEq] at same
  exact ⟨Codec.toItem_injective same.2.2.2.2.2.2.2.2.1,
    Codec.toItem_injective same.2.2.2.2.2.2.2.2.2.2.2.1⟩

/-- Two blocks of one hash differ: their headers, transactions or withdrawals give a collision. -/
private def Clash (a b : AnyBlock) : Prop :=
  (∃ x y, Codec.encode a.2.header = .ok x ∧ Codec.encode b.2.header = .ok y ∧
    IsCollision keccak256 (x, y)) ∨
  (∃ values₁ values₂ pair, a.2.transactions.mapM encodeTransaction = .ok values₁ ∧
    b.2.transactions.mapM encodeTransaction = .ok values₂ ∧
    findIndexedCollision keccak256 values₁ values₂ = some pair ∧ IsCollision keccak256 pair) ∨
  ∃ (ha : .shapella ≤ a.1) (hb : .shapella ≤ b.1) (values₁ values₂ : List ByteArray)
    (pair : ByteArray × ByteArray), (a.2.withdrawals ha).mapM Codec.encode = .ok values₁ ∧
    (b.2.withdrawals hb).mapM Codec.encode = .ok values₂ ∧
    findIndexedCollision keccak256 values₁ values₂ = some pair ∧ IsCollision keccak256 pair

private theorem same_or_clash {config : ChainConfig} {v w : Nat} {p q : Lean.Json}
    {a : CheckedBlock v} {b : CheckedBlock w}
    (ha : checkNewPayload config v p = .ok (.ok a)) (hb : checkNewPayload config w q = .ok (.ok b))
    (hashA : a.block.header.hash = .ok hash) (hashB : b.block.header.hash = .ok hash) :
    (⟨a.fork, a.block⟩ : AnyBlock) = ⟨b.fork, b.block⟩ ∨
      Clash ⟨a.fork, a.block⟩ ⟨b.fork, b.block⟩ := by
  obtain ⟨activeA, ommersA, txA, wA⟩ := checked_shape ha
  obtain ⟨activeB, ommersB, txB, wB⟩ := checked_shape hb
  obtain ⟨x, encA, kA⟩ := Header.hash_eq_ok_iff.mp hashA
  obtain ⟨y, encB, kB⟩ := Header.hash_eq_ok_iff.mp hashB
  by_cases hxy : x = y
  · subst hxy
    obtain ⟨number, time⟩ := number_time encA encB
    rw [number, time, activeB] at activeA
    obtain ⟨f, acc, ⟨header, txs, ommers, ws⟩⟩ := a
    obtain ⟨g, acc', ⟨header', txs', ommers', ws'⟩⟩ := b
    simp only at *
    obtain rfl := Option.some.inj activeA
    obtain rfl := Codec.encode_injective encA encB
    subst ommersA ommersB
    rcases transactionsRoot_binding txA txB with rfl | clash
    · by_cases hf : Fork.shapella ≤ g
      · rcases withdrawalsRoot_binding (wA hf) (wB hf) with e | clash
        · have : ws = ws' := funext fun _ => e
          subst this
          exact .inl rfl
        · exact .inr (.inr (.inr ⟨hf, hf, clash⟩))
      · have : ws = ws' := funext fun h => absurd h hf
        subst this
        exact .inl rfl
    · exact .inr (.inr (.inl clash))
  · exact .inr (.inl ⟨x, y, encA, encB, hxy, kA.trans kB.symm⟩)

/-! ## The payload comes back -/

/-- A block that a build gave does not fail on the chain that the build ran on. -/
private theorem not_fails {transition : TransitionConfiguration} {total : Nat} {chain : BlockChain}
    {block : AnyBlock} {post : Execution.State.State}
    (term : ∀ p, chain.recent.getLast? = some p → passesTerminalCheck transition total p = true)
    (ran : stateTransition chain block.2 false = .ok post) :
    ¬ Fails transition total chain block := by
  rintro (⟨p, hp, hf⟩ | ⟨e, he⟩)
  · rw [term p hp] at hf; cases hf
  · rw [ran] at he; cases he

/-- An invalid block on a known valid parent failed there, on the chain that the node sees now. -/
private theorem fails_here {block : AnyBlock} {post : Execution.State.State}
    (blamed : Blamed root node block) (unknown : node.blocks[root]? = none)
    (hp : node.validPostState block.2.header.parentHash = some post) :
    Fails node.transition (node.totalDifficulty block.2.header.parentHash)
      (node.chainAt block.2.header.parentHash post) block := by
  obtain ⟨b, hb, hv⟩ := validPostState_eq_some_iff.mp hp
  rcases blamed with ⟨c, hc, hi⟩ | ⟨m, post', k, ht, parents, hm, fails⟩
  · rw [hb] at hc
    cases hc
    rw [hv] at hi
    cases hi
  · obtain ⟨b', hb', hv'⟩ := validPostState_eq_some_iff.mp hm
    have kept := k.lookup hb' (by simp [hv', Validity.isAccepted])
    rw [hb] at kept
    cases kept
    rw [hv] at hv'
    cases hv'
    rw [← ht, k.chainAt_eq parents unknown hm post]
    rw [show node.totalDifficulty block.2.header.parentHash =
      m.totalDifficulty block.2.header.parentHash by simp only [totalDifficulty, hb, hb']]
    exact fails

/-! ## Two nodes -/

/-- Both nodes know a hash as the same valid block, and the walks from it are the same. -/
private def Same (one two : Node) (hash : Hash32) : Prop :=
  ∃ (b : KnownBlock) (s : Execution.State.State), one.blocks[hash]? = some b ∧
    two.blocks[hash]? = some b ∧ b.validity = .valid s ∧
    ∀ n, ancestors two.payloadTree n hash = ancestors one.payloadTree n hash ∧
      ∀ x ∈ ancestors one.payloadTree n hash, two.blocks[x]? = one.blocks[x]?

private theorem Same.chainAt (h : Same one two hash) (hc : two.config = one.config)
    (after : Execution.State.State) : two.chainAt hash after = one.chainAt hash after := by
  obtain ⟨_, _, _, _, _, walk⟩ := h
  have recent : two.recentTo hash = one.recentTo hash := by
    unfold recentTo
    rw [(walk 255).1]
    refine congrArg List.reverse (EthLib.Base.filterMap_congr fun x hx => ?_)
    rw [(walk 255).2 x hx]
  simp only [Node.chainAt, hc, recent]

private theorem Same.total (h : Same one two hash) :
    two.totalDifficulty hash = one.totalDifficulty hash := by
  obtain ⟨b, _, hb, hc, _, _⟩ := h
  simp only [totalDifficulty, hb, hc]

/-- A block that ran on its parent runs the same on the chain that the node sees now. -/
private theorem Ran.here {block : AnyBlock} {after : Execution.State.State}
    (h : Ran root node block after) (unknown : node.blocks[root]? = none) :
    ∃ s, node.validPostState block.2.header.parentHash = some s ∧
      (∀ q, (node.chainAt block.2.header.parentHash s).recent.getLast? = some q →
        passesTerminalCheck node.transition
          (node.totalDifficulty block.2.header.parentHash) q = true) ∧
      stateTransition (node.chainAt block.2.header.parentHash s) block.2 false = .ok after := by
  obtain ⟨m, s, k, ht, parents, hm, term, run⟩ := h
  obtain ⟨b, hb, hv⟩ := validPostState_eq_some_iff.mp hm
  have kept := k.lookup hb (by simp [hv, Validity.isAccepted])
  have total : node.totalDifficulty block.2.header.parentHash =
      m.totalDifficulty block.2.header.parentHash := by simp only [totalDifficulty, hb, kept]
  refine ⟨s, k.validPostState hm, ?_, ?_⟩
  · rw [k.chainAt_eq parents unknown hm s, total, ← ht]
    exact term
  · rw [k.chainAt_eq parents unknown hm s]
    exact run

/-- Two nodes from one start that hold one block at each hash that both know. -/
private structure Pair (root : Hash32) (start one two : Node) : Prop where
  parents : start.ValidParents root
  left : Sound root start one
  right : Sound root start two
  consistent : one.Consistent
  config : two.config = one.config
  transition : two.transition = one.transition
  unknownOne : one.blocks[root]? = none
  unknownTwo : two.blocks[root]? = none
  oneBlock : ∀ (hash : Hash32) b c, one.blocks[hash]? = some b → two.blocks[hash]? = some c →
    b.full = c.full

/-- A block of the start is the same valid block in both nodes. -/
private theorem Pair.anchored (p : Pair root start one two) {b : KnownBlock}
    {s : Execution.State.State} (hb : start.blocks[hash]? = some b) (hv : b.validity = .valid s) :
    Same one two hash := by
  have open' : b.validity.isAccepted = false := by simp [hv, Validity.isAccepted]
  have hs : start.validPostState hash = some s := validPostState_eq_some_iff.mpr ⟨b, hb, hv⟩
  refine ⟨b, s, p.left.base.lookup hb open', p.right.base.lookup hb open', hv, fun n => ?_⟩
  rw [p.left.base.ancestors_eq p.parents p.unknownOne n hs,
    p.right.base.ancestors_eq p.parents p.unknownTwo n hs]
  refine ⟨rfl, fun x hx => ?_⟩
  obtain ⟨s', hs'⟩ := p.parents.ancestors_valid
    (p.left.base.lookup_eq_none p.unknownOne) n hs hx
  obtain ⟨c, hc, hcv⟩ := validPostState_eq_some_iff.mp hs'
  have open'' : c.validity.isAccepted = false := by simp [hcv, Validity.isAccepted]
  rw [p.left.base.lookup hc open'', p.right.base.lookup hc open'']

/-- A block that is valid in one node, and judged in the other, is the same valid block there. -/
private theorem Pair.agree (p : Pair root start one two) {l : List Hash32}
    (grown : Grown root start one l hash) :
    ∀ c, two.blocks[hash]? = some c → c.validity.isAccepted = false → Same one two hash := by
  induction grown with
  | anchor hb hv => exact fun _ _ _ => p.anchored hb hv
  | @child l hash b post _ fresh hb hv pow asked ran ih =>
    intro c hc judged
    have full := p.oneBlock hash b c hb hc
    obtain ⟨s, hs, term, run⟩ := ran.here p.unknownOne
    obtain ⟨q, hq, hqv⟩ := validPostState_eq_some_iff.mp hs
    -- Once the parent is judged in the other node, it is the same there.
    have finish (same : Same one two b.full.2.header.parentHash) (entry : b = c) :
        Same one two hash := by
      subst entry
      obtain ⟨_, _, _, _, _, walk⟩ := same
      refine ⟨b, post, hb, hc, hv, fun n => ?_⟩
      cases n with
      | zero => exact ⟨rfl, fun x hx => by simp [ancestors] at hx⟩
      | succ n =>
        simp only [ancestors, payloadTree_lookup, hb, hc, Option.map_some]
        refine ⟨congrArg _ (walk n).1, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · rw [hb, hc]
        · exact (walk n).2 x hx
    cases hcv : c.validity with
    | accepted v w => rw [hcv] at judged; cases judged
    | invalid =>
      exfalso
      obtain ⟨-, blamed⟩ := p.right.invalid hash c hc hcv
      rw [← full] at blamed
      have valid : ∃ s', two.validPostState b.full.2.header.parentHash = some s' := by
        rcases blamed with ⟨d, hd, hdv⟩ | ⟨m, s', k, -, -, hm, -⟩
        · obtain ⟨b', s', hb', hc', hv', -⟩ := ih d hd (by simp [hdv, Validity.isAccepted])
          rw [hd] at hc'
          cases hc'
          rw [hdv] at hv'
          cases hv'
        · exact ⟨s', k.validPostState hm⟩
      obtain ⟨s', hs'⟩ := valid
      obtain ⟨d, hd, hdv⟩ := validPostState_eq_some_iff.mp hs'
      have same := ih d hd (by simp [hdv, Validity.isAccepted])
      have fails := fails_here blamed p.unknownTwo hs'
      obtain ⟨b', _, hb', hc', _, _⟩ := id same
      rw [hd] at hc'
      cases hc'
      rw [hq] at hb'
      cases hb'
      rw [hqv] at hdv
      cases hdv
      rw [same.chainAt p.config, same.total, p.transition] at fails
      exact not_fails term run fails
    | valid post' =>
      obtain ⟨l', grown'⟩ := p.right.valid hash c post' hc hcv
      -- The parent is valid in the other node too, since the root is unknown in the first one.
      have parent : ∃ s', two.validPostState b.full.2.header.parentHash = some s' := by
        rcases p.right.parents.parent hash c post' hc hcv with h | h
        · rw [full]; exact h
        · have : b.full.2.header.parentHash = root := by rw [full]; exact h
          rw [this, p.unknownOne] at hq
          cases hq
      obtain ⟨s', hs'⟩ := parent
      obtain ⟨d, hd, hdv⟩ := validPostState_eq_some_iff.mp hs'
      have same := ih d hd (by simp [hdv, Validity.isAccepted])
      refine finish same ?_
      cases grown' with
      | anchor hs hsv =>
        have judged' := by simpa [Validity.isAccepted] using congrArg Validity.isAccepted hsv
        have inOne := p.left.base.lookup hs judged'
        have inTwo := p.right.base.lookup hs judged'
        rw [hb] at inOne
        rw [hc] at inTwo
        exact (Option.some.inj inOne).trans (Option.some.inj inTwo).symm
      | child _ _ hc' hcv' pow' _ ran' =>
        rw [hc] at hc'
        cases hc'
        rw [hcv] at hcv'
        cases hcv'
        obtain ⟨t, ht, -, run'⟩ := ran'.here p.unknownTwo
        rw [← full] at ht run'
        rw [hs'] at ht
        cases ht
        obtain ⟨b', _, hb', hc'', _, _⟩ := id same
        rw [hd] at hc''
        cases hc''
        rw [hq] at hb'
        cases hb'
        rw [hqv] at hdv
        cases hdv
        rw [same.chainAt p.config, run] at run'
        cases run'
        obtain ⟨blk, pw, vv⟩ := b
        obtain ⟨blk', pw', vv'⟩ := c
        simp only at full hv hcv pow pow'
        subst full hv hcv pow pow'
        rfl

/-! ## The other node catches up -/

/-- Validation runs blocks and adds none: each block after it was known before, with one body. -/
private theorem validateChain_full (node : Node) (fuel : Nat) (hash : Hash32) :
    ∀ (x : Hash32) c, (node.validateChain fuel hash).blocks[x]? = some c →
      ∃ b, node.blocks[x]? = some b ∧ b.full = c.full := by
  induction fuel generalizing hash with
  | zero => exact fun x c hc => ⟨c, hc, rfl⟩
  | succ fuel ih =>
    intro x c hc
    cases hx : node.blocks[hash]? with
    | none =>
      simp only [Node.validateChain, hx] at hc
      exact ⟨c, hc, rfl⟩
    | some b =>
      obtain ⟨blk, pow, v⟩ := b
      cases v with
      | valid post =>
        simp only [Node.validateChain, hx] at hc
        exact ⟨c, hc, rfl⟩
      | invalid =>
        simp only [Node.validateChain, hx] at hc
        exact ⟨c, hc, rfl⟩
      | accepted v' p' =>
        have before := ih blk.2.header.parentHash
        have put (d : KnownBlock) (hd : d.full = blk)
            (h : ((node.validateChain fuel blk.2.header.parentHash).recordBlock hash d).blocks[x]? =
              some c) : ∃ b, node.blocks[x]? = some b ∧ b.full = c.full := by
          by_cases hne : x = hash
          · subst hne
            rw [recorded] at h
            cases h
            exact ⟨_, hx, hd.symm⟩
          · rw [recordBlock_lookup_of_ne _ _ hne] at h
            exact before x c h
        cases hp : (node.validateChain fuel blk.2.header.parentHash).blocks[
            blk.2.header.parentHash]? with
        | none =>
          simp only [Node.validateChain, hx, hp] at hc
          exact before x c hc
        | some q =>
          obtain ⟨blk', pow', w⟩ := q
          cases w with
          | accepted w' q' =>
            simp only [Node.validateChain, hx, hp] at hc
            exact before x c hc
          | invalid =>
            simp only [Node.validateChain, hx, hp] at hc
            exact put _ rfl hc
          | valid post =>
            simp only [Node.validateChain, hx, hp] at hc
            cases hRun : newPayloadOnChain
                (node.validateChain fuel blk.2.header.parentHash).transition
                ((node.validateChain fuel blk.2.header.parentHash).totalDifficulty
                  blk.2.header.parentHash)
                ((node.validateChain fuel blk.2.header.parentHash).chainAt
                  blk.2.header.parentHash post) v' p' with
            | error e =>
              simp only [Node.executeOn, hRun] at hc
              exact before x c hc
            | ok answer =>
              cases hi : answer.imported with
              | some payload =>
                simp only [Node.executeOn, hRun, Node.recordExecution, hi] at hc
                exact put _ rfl hc
              | none =>
                by_cases hs : answer.payloadStatus.status = .invalid
                · simp only [Node.executeOn, hRun, Node.recordExecution, hi, hs, ite_true] at hc
                  exact put _ rfl hc
                · simp only [Node.executeOn, hRun, Node.recordExecution, hi, hs, ite_false] at hc
                  exact before x c hc

private theorem Pair.validateChain (p : Pair root start one two) (fuel : Nat) (hash : Hash32) :
    Pair root start one (two.validateChain fuel hash) where
  parents := p.parents
  left := p.left
  right := p.right.validateChain fuel hash
  consistent := p.consistent
  config := (validateChain_config _ _ _).trans p.config
  transition :=
    (congrArg Node.transition (validateChain_with_blocks two fuel hash) :).trans p.transition
  unknownOne := p.unknownOne
  unknownTwo := by
    cases h : (two.validateChain fuel hash).blocks[root]? with
    | none => rfl
    | some c =>
      obtain ⟨b, hb, -⟩ := validateChain_full two fuel hash root c h
      rw [p.unknownTwo] at hb
      cases hb
  oneBlock := fun x b c hb hc => by
    obtain ⟨d, hd, full⟩ := validateChain_full two fuel hash x c hc
    exact (p.oneBlock x b d hb hd).trans full

/-- A payload that ran on a known valid parent is recorded as valid, with the state after it. -/
private theorem executeOn_valid {block : AnyBlock} {s after : Execution.State.State} {q :
    -- Premise of the step.
    KnownBlock}
    (asked : Asked node.config version params block)
    -- Premise of the step.
    (hq : node.blocks[block.2.header.parentHash]? = some q)
    -- Premise of the step.
    (hash' : q.toRecentBlock.header.hash = .ok block.2.header.parentHash)
    -- Premise of the step.
    (term : ∀ q, (node.chainAt block.2.header.parentHash s).recent.getLast? = some q →
      passesTerminalCheck node.transition
        (node.totalDifficulty block.2.header.parentHash) q = true)
    -- Premise of the step.
    (run : stateTransition (node.chainAt block.2.header.parentHash s) block.2 false = .ok after) :
    -- Conclusion of the step.
    node.executeOn hash block s version params =
      (.ok
        { payloadStatus :=
            { status := .valid, latestValidHash := block.2.header.hash.toOption }
          reason := none },
        node.recordBlock hash ⟨block, none, .valid after⟩) := by
  obtain ⟨checked, hCheck, rfl⟩ := asked
  have last := recentTo_getLast? hq
  have answer := newPayloadOnChain_of_stateTransition_ok
    (chain := node.chainAt checked.block.header.parentHash s) hCheck last hash' (term _ last) run
  simp only [Node.executeOn, answer, Node.recordExecution, NewPayloadOnChainAnswer.toAnswer]

/-- A node that knows a block and validates its chain ends with the entry of the other node. -/
private theorem Pair.converge {l : List Hash32} (grown : Grown root start one l hash) :
    ∀ (fuel : Nat) (two : Node), Pair root start one two → l.length ≤ fuel →
      two.blocks[hash]? ≠ none →
      (two.validateChain fuel hash).blocks[hash]? = one.blocks[hash]? := by
  induction grown with
  | @anchor hash b s hb hv =>
    intro fuel two p _ _
    obtain ⟨b', _, inOne, inTwo, hv', _⟩ := p.anchored hb hv
    rw [inOne, validateChain_lookup inTwo (by simp [hv', Validity.isAccepted])]
  | @child l hash b post parent fresh hb hv pow asked ran ih =>
    intro fuel two p enough known
    cases fuel with
    | zero => simp at enough
    | succ fuel =>
      cases hc : two.blocks[hash]? with
      | none => exact absurd hc known
      | some c =>
        by_cases judged : c.validity.isAccepted = false
        · obtain ⟨b', _, inOne, inTwo, _, _⟩ :=
            p.agree (.child parent fresh hb hv pow asked ran) c hc judged
          rw [validateChain_lookup hc judged, inOne, ← hc, inTwo]
        · obtain ⟨blk, pw, v⟩ := c
          cases v with
          | valid s => simp [Validity.isAccepted] at judged
          | invalid => simp [Validity.isAccepted] at judged
          | accepted v' p' =>
            obtain ⟨blk', pw', vv⟩ := b
            have full := p.oneBlock hash _ _ hb hc
            simp only at full hv pow ran asked parent ih
            subst full hv pow
            obtain ⟨asked', knownParent⟩ := p.right.accepted hash _ v' p' hc rfl
            have pv := p.validateChain fuel blk'.2.header.parentHash
            have landed := ih fuel two p (by simpa using enough) knownParent
            obtain ⟨s, hs, term, run⟩ := ran.here p.unknownOne
            obtain ⟨q, hq, hqv⟩ := validPostState_eq_some_iff.mp hs
            rw [hq] at landed
            have same := pv.agree parent q landed (by simp [hqv, Validity.isAccepted])
            obtain ⟨qb, qp, qv⟩ := q
            simp only at hqv
            subst hqv
            simp only [Node.validateChain, hc, landed]
            rw [executeOn_valid (after := post) (by rw [pv.config, ← p.config]; exact asked') landed
              (p.consistent _ _ hq).1
              (by rw [same.chainAt pv.config, same.total, pv.transition]; exact term)
              (by rw [same.chainAt pv.config]; exact run), recorded, hb]

/-- Every hash of the chain of a block is known in a node that knows the block. -/
private theorem Pair.knows (p : Pair root start one two) {l : List Hash32}
    (grown : Grown root start one l hash) (known : two.blocks[hash]? ≠ none) :
    ∀ x ∈ l, two.blocks[x]? ≠ none := by
  induction grown with
  | anchor =>
    intro x hx
    rw [List.mem_singleton] at hx
    subst hx
    exact known
  | @child l hash b post parent fresh hb hv pow asked ran ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact known
    refine ih ?_ x hx
    cases hc : two.blocks[hash]? with
    | none => exact absurd hc known
    | some c =>
      have full := p.oneBlock hash b c hb hc
      cases hcv : c.validity with
      | accepted v w =>
        rw [full]
        exact (p.right.accepted hash c v w hc hcv).2
      | invalid =>
        obtain ⟨_, _, hb', hc', hv', _⟩ := p.agree (.child parent fresh hb hv pow asked ran) c hc
          (by simp [hcv, Validity.isAccepted])
        rw [hc] at hc'
        cases hc'
        rw [hcv] at hv'
        cases hv'
      | valid s =>
        rcases p.right.parents.parent hash c s hc hcv with ⟨s', hs'⟩ | h
        · obtain ⟨d, hd, -⟩ := validPostState_eq_some_iff.mp hs'
          rw [full]
          exact fun none => by cases hd.symm.trans none
        · obtain ⟨t, ht, -, -⟩ := ran.here p.unknownOne
          obtain ⟨d, hd, -⟩ := validPostState_eq_some_iff.mp ht
          rw [full] at hd
          have h' : c.full.2.header.parentHash = root := h
          rw [h', p.unknownOne] at hd
          cases hd

/-- An update that names a known block runs it, and the node then has the entry of the other. -/
private theorem Pair.update (p : Pair root start one two) {l : List Hash32} {state :
    ForkchoiceState}
    {attributes : Option Lean.Json}
    (grown : Grown root start one l hash) (known : two.blocks[hash]? ≠ none)
    (named : forkchoiceUpdatedParams version params = .ok (state, attributes))
    (head : state.headBlockHash = hash) :
    (two.forkchoiceUpdatedStep version params).2.blocks[hash]? = one.blocks[hash]? := by
  rw [(update_shape two version params).1]
  simp only [Node.validateHead, named, head]
  refine Pair.converge grown _ two p ?_ known
  exact ByHash.length_le_size grown.nodup fun x hx =>
    Std.TreeMap.mem_iff_isSome_getElem?.mpr
      (Option.isSome_iff_ne_none.mpr (p.knows grown known x hx))

/-- Each known block is one of the start, or passed the checks of a request. -/
private theorem Sound.origin (h : Sound root start node) {b : KnownBlock}
    (hb : node.blocks[hash]? = some b) :
    (∃ d s, start.blocks[hash]? = some d ∧ d.validity = .valid s) ∨
      ∃ v p, Asked node.config v p b.full := by
  cases hv : b.validity with
  | accepted v p => exact .inr ⟨v, p, (h.accepted hash b v p hb hv).1⟩
  | invalid => exact .inr (h.invalid hash b hb hv).1
  | valid s =>
    obtain ⟨l, g⟩ := h.valid hash b s hb hv
    cases g with
    | anchor hd hdv => exact .inl ⟨_, _, hd, hdv⟩
    | child _ _ hc _ _ asked _ =>
      rw [hb] at hc
      cases hc
      exact .inr asked

/-- One hash is one block in both nodes, or the two blocks give a collision. -/
private theorem one_block (left : Sound root start one) (right : Sound root start two)
    (hOne : one.Consistent) (hTwo : two.Consistent) (hc : two.config = one.config)
    {b c : KnownBlock} (hb : one.blocks[hash]? = some b) (hd : two.blocks[hash]? = some c) :
    b.full = c.full ∨ Clash b.full c.full := by
  have fromStart (h : ∃ d s, start.blocks[hash]? = some d ∧ d.validity = .valid s) :
      b.full = c.full := by
    obtain ⟨d, s, hs, hv⟩ := h
    have judged : d.validity.isAccepted = false := by simp [hv, Validity.isAccepted]
    have e₁ := left.base.lookup hs judged
    have e₂ := right.base.lookup hs judged
    rw [hb] at e₁
    rw [hd] at e₂
    cases e₁
    cases e₂
    rfl
  rcases left.origin hb with h | ⟨v, p, x, askedX, fullX⟩
  · exact .inl (fromStart h)
  rcases right.origin hd with h | ⟨w, q, y, askedY, fullY⟩
  · exact .inl (fromStart h)
  rw [hc] at askedY
  have hashX := (hOne hash b hb).1
  have hashY := (hTwo hash c hd).1
  obtain ⟨blk, pow, vv⟩ := b
  obtain ⟨blk', pow', vv'⟩ := c
  simp only at fullX fullY
  subst fullX fullY
  exact same_or_clash askedX askedY hashX hashY

/-- A payload that passed the checks and is answered invalid is known as invalid afterwards. -/
private theorem known_invalid {checked : CheckedBlock version} {status : PayloadStatus}
    -- Premise of the step.
    {reason : Option PayloadError} {next : Node}
    -- Premise of the step.
    (hCheck : checkNewPayload node.config version params = .ok (.ok checked))
    -- Premise of the step.
    (hHash : checked.block.header.hash = .ok hash)
    -- Premise of the step.
    (h : node.newPayloadStep version params =
      (.ok { payloadStatus := status, reason := reason }, next))
    -- Premise of the step.
    (hi : status.status = .invalid) :
    -- Conclusion of the step.
    ∃ c, next.blocks[hash]? = some c ∧ c.validity = .invalid := by
  have run (fresh : Fresh node hash) :
      ∃ c, next.blocks[hash]? = some c ∧ c.validity = .invalid := by
    rw [newPayloadStep_of_fresh hCheck hHash fresh] at h
    cases hp : node.blocks[checked.block.header.parentHash]? with
    | none =>
      simp only [Node.newPayloadOnParent, hp, Prod.mk.injEq, Except.ok.injEq,
        NewPayloadAnswer.mk.injEq] at h
      obtain ⟨⟨rfl, -⟩, -⟩ := h
      cases hi
    | some b =>
      obtain ⟨blk, pow, v⟩ := b
      cases v with
      | accepted v' p' =>
        simp only [Node.newPayloadOnParent, hp, Prod.mk.injEq, Except.ok.injEq,
          NewPayloadAnswer.mk.injEq] at h
        obtain ⟨⟨rfl, -⟩, -⟩ := h
        cases hi
      | invalid =>
        simp only [Node.newPayloadOnParent, hp, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        exact ⟨_, recorded _ _ _, rfl⟩
      | valid post =>
        by_cases hh : checked.block.header.parentHash = node.forkchoice.headBlockHash
        · simp only [Node.newPayloadOnParent, hp, ite_eq_left hh] at h
          cases hRun : newPayloadOnChain node.transition
              (node.totalDifficulty checked.block.header.parentHash)
              (node.chainAt checked.block.header.parentHash post) version params with
          | error e =>
            simp only [Node.executeOn, hRun, Prod.mk.injEq] at h
            cases h.1
          | ok answer =>
            obtain ⟨st, re, im⟩ := answer
            simp only [Node.executeOn, hRun, NewPayloadOnChainAnswer.toAnswer, Prod.mk.injEq,
              Except.ok.injEq, NewPayloadAnswer.mk.injEq] at h
            obtain ⟨⟨rfl, -⟩, rfl⟩ := h
            cases im with
            | some payload =>
              have := (of_newPayloadOnChain_some hRun).1
              simp_all
            | none =>
              simp only [Node.recordExecution, hi, ite_true]
              exact ⟨_, recorded _ _ _, rfl⟩
        · simp only [Node.newPayloadOnParent, hp, ite_eq_right hh, Prod.mk.injEq, Except.ok.injEq,
            NewPayloadAnswer.mk.injEq] at h
          obtain ⟨⟨rfl, -⟩, -⟩ := h
          cases hi
  cases hk : node.blocks[hash]? with
  | none => exact run fun c hc => by rw [hk] at hc; cases hc
  | some b =>
    obtain ⟨blk, pow, v⟩ := b
    cases v with
    | accepted v' p' => exact run (fresh_of hk rfl)
    | valid post =>
      rw [newPayloadStep_of_known_valid hCheck hHash hk rfl] at h
      simp only [Prod.mk.injEq, Except.ok.injEq, NewPayloadAnswer.mk.injEq] at h
      obtain ⟨⟨rfl, -⟩, -⟩ := h
      cases hi
    | invalid =>
      simp only [Node.newPayloadStep, hCheck, hHash, hk, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨_, hk, rfl⟩

end Part0

section Part1

open EthLib EthLib.Base

section Beacon

open EthLib.Consensus EthLib.Consensus.Store

variable {preset : Preset} {fork : Fork} {config : Config} {store : Store preset}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}

/-- The header of a payload keeps its block hash. -/
private theorem header_hash {p : Consensus.ExecutionPayload preset fork}
    {header : ExecutionPayloadHeader preset fork} (made : p.header = .ok header) :
    header.blockHash = p.blockHash := by
  unfold Consensus.ExecutionPayload.header at made
  obtain ⟨_, -, rest⟩ := bind_ok_iff.mp made
  dsimp only at rest
  split at rest
  · obtain ⟨_, -, rest⟩ := bind_ok_iff.mp rest
    cases rest
    rfl
  · cases rest
    rfl

/-- An epoch keeps the latest payload header. -/
private theorem epoch_header {checks : SignatureChecks} {state after : BeaconState preset fork}
    (computed : processEpoch config checks state = .ok after) :
    after.latestExecutionPayloadHeader = state.latestExecutionPayloadHeader := by
  refine (processEpoch_trace computed).transport
    (fun s t => t.latestExecutionPayloadHeader = s.latestExecutionPayloadHeader)
    (fun _ => rfl) (by intro _ _ _ one two; exact Eq.trans two one) ?_
  intro k _ a b ok
  have edge := EpochStage.action_cases.mp ok
  by_cases reset : k = .randaoReset
  · subst reset
    simp only [EpochStage.Edge] at edge
    obtain ⟨_, _, _, _, _, _, rfl⟩ := processRandaoMixesReset_eq edge
    rfl
  by_cases moved : k = .proposerLookahead
  · subst moved
    simp only [EpochStage.Edge] at edge
    split at edge
    · unfold processProposerLookahead at edge
      simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at edge
      obtain ⟨_, _, _, _, _, _, rfl⟩ := edge
      rfl
    · rw [edge]
  exact (edge.payloadInputs ⟨reset, moved⟩).latestExecutionPayloadHeader

/-- The slots keep the latest payload header. -/
private theorem slots_header {checks : SignatureChecks} {state after : BeaconState preset fork}
    {slot : Slot} (computed : processSlots config checks state slot = .ok after) :
    after.latestExecutionPayloadHeader = state.latestExecutionPayloadHeader := by
  refine relation_of_processSlots
    (fun s t => t.latestExecutionPayloadHeader = s.latestExecutionPayloadHeader)
    (fun _ => rfl) (fun one two => two.trans one) (fun {s t} first => ?_) computed
  obtain ⟨run, rfl⟩ := advanceSlot_steps first
  obtain ⟨_, cached⟩ := processSlot_ok run.cachedOk
  have start : run.cached.latestExecutionPayloadHeader = s.latestExecutionPayloadHeader := by
    rw [cached]
  obtain ⟨_, epochedOk⟩ | ⟨_, same⟩ := processEpochIfLastSlot_cases run.epochedOk
  · exact (epoch_header epochedOk).trans start
  · rw [AdvanceSlotRun.result, same]
    exact start

/-- A block builds on the payload hash of the state before it, and leaves its own hash. -/
private theorem block_header (capella : .shapella ≤ fork) (range : .bellatrix ≤ fork ∧ fork <
    -- Premise of the step.
    .glamsterdam)
    {checks : SignatureChecks} {engine : ExecutionEngine preset fork}
    {state after : BeaconState preset fork} {block : BeaconBlock preset fork}
    -- Premise of the step.
    (computed : processBlock config checks engine state block = .ok after) :
    -- Conclusion of the step.
    (block.body.executionPayload range).parentHash =
        (state.latestExecutionPayloadHeader range).blockHash ∧
      -- Conclusion of the step.
      (after.latestExecutionPayloadHeader range).blockHash =
        (block.body.executionPayload range).blockHash := by
  have none' : fork < .glamsterdam := range.2
  obtain ⟨run, rfl⟩ := processBlock_ok computed
  have headedOk := run.input.headedOk
  rw [run.input.parentedBefore none'] at headedOk
  obtain ⟨execution, -, revealedOk⟩ := run.exists_execution range.1
  have paid := execution.payloadOk range (.inl capella)
  have headed := payloadInputs_processBlockHeader headedOk
  have drawn := payloadInputs_processWithdrawals (execution.withdrawnOk capella)
  have before : execution.withdrawn.latestExecutionPayloadHeader =
      state.latestExecutionPayloadHeader :=
    drawn.latestExecutionPayloadHeader.trans headed.latestExecutionPayloadHeader
  obtain ⟨-, header, made, wrote⟩ := processExecutionPayload_ok paid
  have randao := payloadInputs_processRandao revealedOk
  have voting : PayloadInputs run.input.revealed run.input.voted := by
    by_cases heze : fork < .hegota
    · exact payloadInputs_processEth1Data (run.input.votedOk heze)
    · rw [run.input.votedSkipped (Nat.le_of_not_lt heze)]
      exact PayloadInputs.refl _
  have rest := voting.trans <| (payloadInputs_processOperations run.operatedOk).trans <|
    run.syncedStep_of PayloadInputs PayloadInputs.refl fun _ ok =>
      payloadInputsLaws.processSyncAggregate ok
  refine ⟨?_, ?_⟩
  · rw [processExecutionPayload_parentHash paid (.inl capella), before]
  · have last := rest.latestExecutionPayloadHeader.trans randao.latestExecutionPayloadHeader
    have wrote' : execution.result = _ := wrote
    rw [last]
    show (execution.result.latestExecutionPayloadHeader range).blockHash = _
    rw [wrote']
    exact header_hash made

/-- The state after a block names the payload of the block. -/
private theorem state_hash (capella : .shapella ≤ fork) (range : .bellatrix ≤ fork ∧ fork <
    -- Premise of the step.
    .glamsterdam)
    (reachable : ReachableAt config anchorState anchorBlock store)
    -- Premise of the step.
    (genuine : (anchorState.latestExecutionPayloadHeader range).blockHash =
      (anchorBlock.body.executionPayload range).blockHash)
    {root : Root} {block : BeaconBlock preset fork}
    -- Premise of the step.
    (found : store.blocks[root]? = some ⟨fork, block⟩) :
    -- Conclusion of the step.
    ∃ state, store.blockStates[root]? = some ⟨fork, state⟩ ∧
      -- Conclusion of the step.
      (state.latestExecutionPayloadHeader range).blockHash =
        (block.body.executionPayload range).blockHash := by
  obtain ⟨state, held, isAnchor, notAnchor⟩ := reachable.blockStatesFromParents found
  refine ⟨state, held, ?_⟩
  by_cases same : block = anchorBlock
  · rw [isAnchor same, same]
    exact genuine
  · obtain ⟨before, checks, engine, signed, -, rfl, -, transition⟩ := notAnchor same
    obtain ⟨run, rfl⟩ := stateTransition_steps transition
    exact (block_header capella range run.block.processedOk).2

/-- The payload of a block builds on the payload of its parent block. -/
private theorem linked_payloads (capella : .shapella ≤ fork)
    -- Premise of the step.
    (range : .bellatrix ≤ fork ∧ fork < .glamsterdam)
    (reachable : ReachableAt config anchorState anchorBlock store)
    -- Premise of the step.
    (genuine : (anchorState.latestExecutionPayloadHeader range).blockHash =
      (anchorBlock.body.executionPayload range).blockHash)
    -- Premise of the step.
    (unknown : store.blocks[anchorBlock.parentRoot]? = none)
    {root : Root} {block parent : BeaconBlock preset fork}
    -- Premise of the step.
    (found : store.blocks[root]? = some ⟨fork, block⟩)
    -- Premise of the step.
    (parentFound : store.blocks[block.parentRoot]? = some ⟨fork, parent⟩) :
    -- Conclusion of the step.
    (block.body.executionPayload range).parentHash =
      (parent.body.executionPayload range).blockHash := by
  obtain ⟨state, held, isAnchor, notAnchor⟩ := reachable.blockStatesFromParents found
  have ne : block ≠ anchorBlock := by
    rintro rfl
    rw [unknown] at parentFound
    cases parentFound
  obtain ⟨before, checks, engine, signed, -, rfl, preFound, transition⟩ := notAnchor ne
  obtain ⟨state', held', hash⟩ := state_hash capella range reachable genuine parentFound
  rw [preFound] at held'
  cases held'
  obtain ⟨run, rfl⟩ := stateTransition_steps transition
  rw [(block_header capella range run.block.processedOk).1, slots_header run.advancedOk]
  exact hash

end Beacon

end Part1

section Part2

open EthLib EthLib.Base

section Steps

open EthLib.Consensus EthLib.Consensus.Store EthLib.Serialization.Ssz

variable {preset : Preset} {fork : Fork} {config : Config} {store : Store preset}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}

/-- What the blocks and the states of a store say about payloads, after any steps. -/
private structure Held (range : .bellatrix ≤ fork ∧ fork < .glamsterdam) (orphanParent : Root)
    (store : Store preset) : Prop where
  linked : store.Linked fork orphanParent
  rooted : ∀ (r : Root) b, store.blocks[r]? = some b →
    ∃ value : BeaconBlock preset fork, b = ⟨fork, value⟩ ∧ SszType.hashTreeRoot value = .ok r
  only : ∀ (r : Root) s, store.blockStates[r]? = some s →
    ∃ value : BeaconState preset fork, s = ⟨fork, value⟩
  hash : ∀ (r : Root) (b : BeaconBlock preset fork) (s : BeaconState preset fork),
    store.blocks[r]? = some ⟨fork, b⟩ → store.blockStates[r]? = some ⟨fork, s⟩ →
    (s.latestExecutionPayloadHeader range).blockHash = (b.body.executionPayload range).blockHash
  link : ∀ (r : Root) (b p : BeaconBlock preset fork), store.blocks[r]? = some ⟨fork, b⟩ →
    store.blocks[b.parentRoot]? = some ⟨fork, p⟩ →
    (b.body.executionPayload range).parentHash = (p.body.executionPayload range).blockHash

/-- The facts read only the blocks and the states, so they pass to a part of the store. -/
private theorem Held.part {range : .bellatrix ≤ fork ∧ fork < .glamsterdam} {orphanParent : Root}
    {after : Store preset} (h : Held range orphanParent store)
    (linked : after.Linked fork orphanParent)
    (blocks : ∀ (r : Root) b, after.blocks[r]? = some b → store.blocks[r]? = some b)
    (states : ∀ (r : Root) s, after.blockStates[r]? = some s → store.blockStates[r]? = some s) :
    Held range orphanParent after :=
  ⟨linked, fun r b f => h.rooted r b (blocks r _ f), fun r s f => h.only r s (states r _ f),
    fun r b s f g => h.hash r b s (blocks r _ f) (states r _ g),
    fun r b p f g => h.link r b p (blocks r _ f) (blocks _ _ g)⟩

/-- The facts hold after any steps of imports, validations and removals from the anchor. -/
private theorem held_of_steps (capella : .shapella ≤ fork)
    -- Premise of the step.
    (range : .bellatrix ≤ fork ∧ fork < .glamsterdam)
    -- Premise of the step.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- Premise of the step.
    (genuine : (anchorState.latestExecutionPayloadHeader range).blockHash =
      (anchorBlock.body.executionPayload range).blockHash)
    {optimistic : OptimisticStore preset fork}
    (steps : OptimisticStore.Interleaved config anchorState anchorBlock optimistic store) :
    -- Conclusion of the step.
    Held range anchorBlock.parentRoot store := by
  induction steps with
  | start reachable unknown _ _ =>
    refine ⟨reachable.linked_of_unknown anchorSlot unknown, fun r b f => ?_, fun r s f => ?_,
      fun r b s f g => ?_, fun r b p f g =>
        linked_payloads capella range reachable genuine unknown f g⟩
    · obtain ⟨value, rfl⟩ := reachable.block_of_fork f
      exact ⟨value, rfl, reachable.root f⟩
    · obtain ⟨g, s⟩ := s
      obtain rfl : g = fork := reachable.fork_of_blockState f
      exact ⟨s, rfl⟩
    · obtain ⟨t, held, same⟩ := state_hash capella range reachable genuine f
      rw [g] at held
      cases held
      exact same
  | frame _ blocks states ih =>
    exact ih.part (ih.linked.of_maps blocks states) (fun _ _ f => blocks ▸ f)
      (fun _ _ f => states ▸ f)
  | @importBlock _ store after checks sources signed root _ hashed fresh added ne ih =>
    have new : ¬ store.blocks.contains root := by
      simp [Std.TreeMap.contains_eq_isSome_getElem?, fresh]
    obtain ⟨blocks, pre, state, parentState, transition, states⟩ :=
      onBlock_insert hashed new added
    obtain ⟨pre, rfl⟩ := ih.only _ _ parentState
    have moved := stateTransition_of_stateTransitionAcross transition
    obtain ⟨earlier, atSlot⟩ := stateTransition_slot moved
    have linked := ih.linked.insert (block := ⟨fork, signed.message⟩) fresh ne parentState
      earlier atSlot blocks states
    obtain ⟨run, ran⟩ := stateTransition_steps moved
    have headers := block_header capella range run.block.processedOk
    have fromBlocks : ∀ (r : Root) b, after.blocks[r]? = some b →
        (r = root ∧ b = ⟨fork, signed.message⟩) ∨ (r ≠ root ∧ store.blocks[r]? = some b) := by
      intro r b f
      rw [blocks, getElem?_insert_root] at f
      split at f
      · rename_i same
        exact .inl ⟨same.symm, (Option.some.inj f).symm⟩
      · rename_i other
        exact .inr ⟨fun h => other h.symm, f⟩
    have fromStates : ∀ (r : Root) s, after.blockStates[r]? = some s →
        (r = root ∧ s = ⟨fork, state⟩) ∨ (r ≠ root ∧ store.blockStates[r]? = some s) := by
      intro r s f
      rw [states, getElem?_insert_root] at f
      split at f
      · rename_i same
        exact .inl ⟨same.symm, (Option.some.inj f).symm⟩
      · rename_i other
        exact .inr ⟨fun h => other h.symm, f⟩
    refine ⟨linked, fun r b f => ?_, fun r s f => ?_, fun r b s f g => ?_, fun r b p f g => ?_⟩
    · rcases fromBlocks r b f with ⟨rfl, rfl⟩ | ⟨-, f⟩
      · exact ⟨_, rfl, hashed⟩
      · exact ih.rooted r b f
    · rcases fromStates r s f with ⟨-, rfl⟩ | ⟨-, f⟩
      · exact ⟨_, rfl⟩
      · exact ih.only r s f
    · rcases fromBlocks r _ f with ⟨rfl, e⟩ | ⟨other, f⟩
      · rcases fromStates r _ g with ⟨-, e'⟩ | ⟨other, -⟩
        · cases e
          cases e'
          rw [ran]
          exact headers.2
        · exact absurd rfl other
      · rcases fromStates r _ g with ⟨same, -⟩ | ⟨-, g⟩
        · exact absurd same other
        · exact ih.hash r b s f g
    · rcases fromBlocks r _ f with ⟨rfl, e⟩ | ⟨-, old⟩
      · cases e
        rcases fromBlocks _ _ g with ⟨same, e⟩ | ⟨-, g'⟩
        · have low := linked.parentsBelow r _ _ f g
          cases e
          exact absurd low (UInt64.lt_irrefl _)
        · rw [headers.1, slots_header run.advancedOk]
          exact ih.hash _ p pre g' parentState
      · rcases fromBlocks _ _ g with ⟨same, -⟩ | ⟨-, g'⟩
        · have orphan := ih.linked.orphan r _ old (by
            show store.blocks[b.parentRoot]? = none
            rw [same]
            exact fresh)
          exact absurd (same.symm.trans orphan) ne
        · exact ih.link r b p old g'
  | importPayload _ _ ih => exact ih
  | head _ ih => exact ih
  | validated _ _ ih => exact ih
  | invalidated gloas _ _ _ _ => exact absurd gloas (Nat.not_le_of_lt range.2)
  | invalidatedBefore before _ _ removed ih =>
    refine ih.part (ih.linked.removeDescendants removed)
      (fun _ _ f => blocks_of_removeDescendants removed f) (fun r s f => ?_)
    rcases removeDescendants_eq removed with ⟨-, rfl⟩ | ⟨roots, -, -, rfl⟩
    · exact f
    · rw [removeBlocks_blockStates] at f
      split at f
      · cases f
      · exact f

/-- When a filter over a list succeeds, its check succeeds on each entry. -/
private theorem checked_of_filter {α β ε : Type} {f : α → Except ε (Option β)} :
    ∀ (l : List α) {out : List β}, l.filterMapM f = .ok out → ∀ x ∈ l, ∃ y, f x = .ok y
  | [], _, _, x, mem => by cases mem
  | a :: l, out, ok, x, mem => by
    rw [List.filterMapM_cons, bind_ok_iff] at ok
    obtain ⟨y, first, rest⟩ := ok
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨y, first⟩
    · cases y with
      | none => exact checked_of_filter l rest x mem
      | some z =>
        simp only at rest
        rw [bind_ok_iff] at rest
        obtain ⟨more, moreOk, -⟩ := rest
        exact checked_of_filter l moreOk x mem

/-- When a removal succeeds, the descent of each known block from the removed one was found out. -/
private theorem descent_checked {first root : Root} {after : Store preset} {b :
    ForkedBeaconBlock preset}
    (removed : store.removeDescendants fork first = .ok after)
    (known : store.blocks.contains first) (found : store.blocks[root]? = some b) :
    ∃ d, store.isAncestor fork ⟨root, .pending⟩ ⟨first, .pending⟩ = .ok d := by
  unfold removeDescendants at removed
  simp only [known, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind_ok_iff] at removed
  obtain ⟨roots, mapped, -⟩ := removed
  obtain ⟨y, ok⟩ := checked_of_filter _ mapped root (by
    rw [Std.TreeMap.mem_keys, ← Std.TreeMap.contains_iff_mem,
      Std.TreeMap.contains_eq_isSome_getElem?, found]
    rfl)
  rw [bind_ok_iff] at ok
  obtain ⟨d, computed, -⟩ := ok
  exact ⟨d, computed⟩

end Steps

end Part2

section Part3

open EthLib EthLib.Base EthLib.Engine EthLib.Engine.Node
open EthLib.Execution.Blocks

variable {start node later one two : Node} {root hash : Hash32} {version : Nat} {params : Lean.Json}

section Blame

/-- The end of a path of invalid blocks is valid. -/
private theorem descent_end {l : List Hash32} {v : Hash32} (h : node.InvalidDescent l v) :
    ∃ post, node.validPostState v = some post := by
  induction l with
  | nil => exact h
  | cons y rest ih =>
    obtain ⟨b, -, -, -, hr⟩ := h
    exact ih hr

/-- Each block of the path is known as invalid. -/
private theorem descent_invalid {l : List Hash32} {v : Hash32} (h : node.InvalidDescent l v) :
    ∀ x ∈ l, ∃ c, node.blocks[x]? = some c ∧ c.validity = .invalid := by
  induction l with
  | nil => simp
  | cons y rest ih =>
    obtain ⟨b, hb, hi, -, hr⟩ := h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨b, hb, hi⟩
    · exact ih hr x hx

private theorem descent_walk {l : List Hash32} {v : Hash32} (h : node.InvalidDescent l v) :
    ∀ n, l.length ≤ n → Engine.ancestors node.payloadTree n (l.headD v) =
      l ++ Engine.ancestors node.payloadTree (n - l.length) v := by
  induction l with
  | nil => intro n _; simp
  | cons y rest ih =>
    obtain ⟨b, hb, -, hp, hr⟩ := h
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp only [List.length_cons] at hn; omega⟩
    have hm : rest.length ≤ m := by simpa using hn
    have look : node.payloadTree[y]? = some b.toKnownPayload := by
      rw [payloadTree_lookup, hb]
      rfl
    have next : b.toKnownPayload.parentHash = rest.headD v := hp
    simp only [List.headD_cons, Engine.ancestors, look, next, ih hr m hm, List.length_cons,
      Nat.add_sub_add_right, List.cons_append]

/-- The latest valid hash of an invalid block is the valid end of its path. -/
private theorem latest_of_descent {y : Hash32} {rest : List Hash32} {v : Hash32}
    (h : node.InvalidDescent (y :: rest) v) (hn : (y :: rest ++ [v]).Nodup) (hg : node.Grounded)
    {c : KnownBlock} (hc : node.blocks[v]? = some c) (paris : .paris ≤ c.full.1) :
    latestValidHash node.payloadTree y = some v := by
  obtain ⟨post, hpost⟩ := descent_end h
  obtain ⟨c', hc', hv⟩ := validPostState_eq_some_iff.mp hpost
  rw [hc] at hc'
  cases hc'
  have ht : node.payloadTree[v]? = some c.toKnownPayload := by
    rw [payloadTree_lookup, hc]
    rfl
  have hlen : (y :: rest).length + 1 ≤ node.payloadTree.size := by
    have := ByHash.length_le_size (m := node.payloadTree) hn fun x hx => by
      refine Std.TreeMap.mem_iff_isSome_getElem?.mpr ?_
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨d, hd, -⟩ := descent_invalid h x hx
        simp [payloadTree_lookup, hd]
      · rw [List.mem_singleton] at hx
        subst hx
        simp [ht]
    simpa using this
  obtain ⟨m, hm⟩ : ∃ m, node.payloadTree.size - (y :: rest).length = m + 1 :=
    ⟨node.payloadTree.size - (y :: rest).length - 1, by omega⟩
  have hNone : (y :: rest).find? (fun x => (node.payloadTree[x]?).any (·.valid)) = none := by
    rw [List.find?_eq_none]
    intro x hx
    obtain ⟨d, hd, hi⟩ := descent_invalid h x hx
    simp [payloadTree_lookup, hd, KnownBlock.toKnownPayload, hi, Validity.isValid]
  have pow : c.toKnownPayload.isPow = false := by
    show c.powTotalDifficulty.isSome = false
    rw [Bool.eq_false_iff]
    intro some'
    exact absurd ((hg.pow_iff v c hc).mp some') (Nat.not_lt.mpr paris)
  have found : latestValidOnChain node.payloadTree y = some v := by
    have walk := descent_walk h node.payloadTree.size (by omega)
    simp only [List.headD_cons] at walk
    rw [Engine.latestValidOnChain_eq]
    unfold chainOf
    rw [walk, hm, List.find?_append, hNone, Option.none_or, Engine.ancestors, ht]
    simp [ht, KnownBlock.toKnownPayload, hv, Validity.isValid]
  simp [latestValidHash, found, ht, pow]

/-- The latest valid hash of an invalid block is zero when the valid end is of proof of work. -/
private theorem latest_old {y : Hash32} {rest : List Hash32} {v : Hash32}
    (h : node.InvalidDescent (y :: rest) v) (hn : (y :: rest ++ [v]).Nodup) (hg : node.Grounded)
    {c : KnownBlock} (hc : node.blocks[v]? = some c) (old : c.full.1 < .paris) :
    latestValidHash node.payloadTree y = some ZERO_HASH := by
  obtain ⟨post, hpost⟩ := descent_end h
  obtain ⟨c', hc', hv⟩ := validPostState_eq_some_iff.mp hpost
  rw [hc] at hc'
  cases hc'
  have ht : node.payloadTree[v]? = some c.toKnownPayload := by
    rw [payloadTree_lookup, hc]
    rfl
  have hlen : (y :: rest).length + 1 ≤ node.payloadTree.size := by
    have := ByHash.length_le_size (m := node.payloadTree) hn fun x hx => by
      refine Std.TreeMap.mem_iff_isSome_getElem?.mpr ?_
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨d, hd, -⟩ := descent_invalid h x hx
        simp [payloadTree_lookup, hd]
      · rw [List.mem_singleton] at hx
        subst hx
        simp [ht]
    simpa using this
  obtain ⟨m, hm⟩ : ∃ m, node.payloadTree.size - (y :: rest).length = m + 1 :=
    ⟨node.payloadTree.size - (y :: rest).length - 1, by omega⟩
  have hNone : (y :: rest).find? (fun x => (node.payloadTree[x]?).any (·.valid)) = none := by
    rw [List.find?_eq_none]
    intro x hx
    obtain ⟨d, hd, hi⟩ := descent_invalid h x hx
    simp [payloadTree_lookup, hd, KnownBlock.toKnownPayload, hi, Validity.isValid]
  have pow : c.toKnownPayload.isPow = true := by
    show c.powTotalDifficulty.isSome = true
    exact (hg.pow_iff v c hc).mpr old
  have found : latestValidOnChain node.payloadTree y = some v := by
    have walk := descent_walk h node.payloadTree.size (by omega)
    simp only [List.headD_cons] at walk
    rw [Engine.latestValidOnChain_eq]
    unfold chainOf
    rw [walk, hm, List.find?_append, hNone, Option.none_or, Engine.ancestors, ht]
    simp [ht, KnownBlock.toKnownPayload, hv, Validity.isValid]
  simp [latestValidHash, found, ht, pow]

/-- The pair of two nodes, read from the other side. -/
private theorem Pair.symm (p : Pair root start one two) (named : two.Consistent) :
    Pair root start two one :=
  ⟨p.parents, p.right, p.left, named, p.config.symm, p.transition.symm, p.unknownTwo,
    p.unknownOne, fun hash b c hb hc => (p.oneBlock hash c b hc hb).symm⟩

/-- A block that one node calls invalid is not valid in the other. -/
private theorem Pair.not_valid (p : Pair root start one two) (named : two.Consistent) {c :
    KnownBlock}
    (hc : one.blocks[hash]? = some c) (hi : c.validity = .invalid) :
    two.validPostState hash = none := by
  cases hs : two.validPostState hash with
  | none => rfl
  | some s =>
    obtain ⟨b, hb, hv⟩ := validPostState_eq_some_iff.mp hs
    obtain ⟨l, grown⟩ := p.right.valid hash b s hb hv
    obtain ⟨d, _, h₁, h₂, hd, _⟩ := (p.symm named).agree grown c hc
      (by simp [hi, Validity.isAccepted])
    rw [hc] at h₂
    cases h₂
    rw [hi] at hd
    cases hd

/-- A child of a block that is not valid is not valid, in a node that has no older root. -/
private theorem child_not_valid (parents : node.ValidParents root) {b : KnownBlock}
    (hb : node.blocks[hash]? = some b) (ne : b.full.2.header.parentHash ≠ root)
    (bad : node.validPostState b.full.2.header.parentHash = none) :
    node.validPostState hash = none := by
  cases hs : node.validPostState hash with
  | none => rfl
  | some s =>
    obtain ⟨c, hc, hv⟩ := validPostState_eq_some_iff.mp hs
    rw [hb] at hc
    cases hc
    rcases parents.parent hash b s hb hv with ⟨t, ht⟩ | same
    · have ht' : node.validPostState b.full.2.header.parentHash = some t := ht
      rw [bad] at ht'
      cases ht'
    · exact absurd same ne

end Blame

end Part3

section Part4

open EthLib EthLib.Base EthLib.Engine EthLib.Engine.Node
open EthLib.Execution.Blocks (findIndexedCollision)
open EthLib.Execution.Transactions (encodeTransaction)
open EthLib.Cryptography.Hash (IsCollision)
open EthLib.Cryptography.Hash.Keccak (keccak256)
open EthLib.Serialization.Rlp (Codec)

section Bridge

open EthLib.Consensus.Store

variable {preset : Consensus.Preset} {fork : Fork} {store : Consensus.Store preset}

/-- The latest valid hash of an invalid block: the valid end of its path, or zero if that is old. -/
private theorem latest_cases {node : Node} {y : Hash32} {rest : List Hash32} {v : Hash32}
    (h : node.InvalidDescent (y :: rest) v) (hn : (y :: rest ++ [v]).Nodup) (hg : node.Grounded) :
    latestValidHash node.payloadTree y = some v ∨
      (latestValidHash node.payloadTree y = some ZERO_HASH ∧
        ∀ c, node.blocks[v]? = some c → c.full.1 < .paris) := by
  obtain ⟨post, hpost⟩ := descent_end h
  obtain ⟨c, hc, hv⟩ := validPostState_eq_some_iff.mp hpost
  by_cases paris : .paris ≤ c.full.1
  · exact .inl (latest_of_descent h hn hg hc paris)
  · refine .inr ⟨latest_old h hn hg hc (Nat.lt_of_not_le paris), fun d hd => ?_⟩
    rw [hc] at hd
    cases hd
    exact Nat.lt_of_not_le paris

/-- The walk back from an invalid block stops at an invalid block, or leaves the store. -/
private theorem walk_stops (range : .bellatrix ≤ fork ∧ fork < .glamsterdam) (lower :
    -- Premise of the step.
    store.ParentsBelow)
    -- Premise of the step.
    (single : ∀ (r : Consensus.Root) b, store.blocks[r]? = some b →
      ∃ value : Consensus.BeaconBlock preset fork, b = ⟨fork, value⟩)
    -- Premise of the step.
    (link : ∀ (r : Consensus.Root) (block parent : Consensus.BeaconBlock preset fork),
      store.blocks[r]? = some ⟨fork, block⟩ →
      store.blocks[block.parentRoot]? = some ⟨fork, parent⟩ →
      (block.body.executionPayload range).parentHash =
        (parent.body.executionPayload range).blockHash)
    {node : Node}
    -- Premise of the step.
    (known : ∀ (r : Consensus.Root) (block : Consensus.BeaconBlock preset fork),
      store.blocks[r]? = some ⟨fork, block⟩ →
      ∃ b, node.blocks[(block.body.executionPayload range).blockHash]? = some b ∧
        b.full.2.header.parentHash = (block.body.executionPayload range).parentHash)
    {latest v : Hash32}
    -- Premise of the step.
    (named : ∀ (r : Consensus.Root) (block : Consensus.BeaconBlock preset fork),
      store.blocks[r]? = some ⟨fork, block⟩ →
      (block.body.executionPayload range).blockHash = v →
      Consensus.marksLatestValid latest block = true) :
    -- Conclusion of the step.
    ∀ (child root : Consensus.Root) (block : Consensus.BeaconBlock preset fork)
      (rest : List Hash32), store.blocks[child]? = some ⟨fork, block⟩ → block.parentRoot = root →
      node.InvalidDescent ((block.body.executionPayload range).blockHash :: rest) v →
      ∃ found, store.firstInvalidBlock latest child root = .ok found ∧
        -- Conclusion of the step.
        ∀ first, found = some first →
          (blockTree lower).Ancestor (some first) (some child) ∧
          -- Conclusion of the step.
          ∃ value : Consensus.BeaconBlock preset fork, store.blocks[first]? = some ⟨fork, value⟩ ∧
            -- Conclusion of the step.
            ∃ c, node.blocks[(value.body.executionPayload range).blockHash]? = some c ∧
              -- Conclusion of the step.
              c.validity = .invalid := by
  intro child root
  induction child, root using firstInvalidBlock.induct (store := store)
    (latestValidHash := latest) with
  | case1 child root rootFound =>
    intro block rest found parent descent
    exact ⟨none, firstInvalidBlock_of_unknown rootFound, fun _ h => by cases h⟩
  | case2 child root b rootFound marks =>
    intro block rest found parent descent
    refine ⟨some child, firstInvalidBlock_of_named rootFound marks, fun first h => ?_⟩
    cases h
    exact ⟨.refl _, block, found, descent_invalid descent _ List.mem_cons_self⟩
  | case3 child root b rootFound unmarked orphan =>
    intro block rest found parent descent
    exact ⟨none, firstInvalidBlock_of_orphan rootFound (by simpa using unmarked) orphan,
      fun _ h => by cases h⟩
  | case4 child root b rootFound unmarked p parentFound parentLower ih =>
    intro block rest found parent descent
    obtain ⟨value, rfl⟩ := single root b rootFound
    subst parent
    -- The payload of the parent is the next block of the path, and it is not its valid end.
    obtain ⟨c, hc, hi, hp, hr⟩ := descent
    obtain ⟨c', hc', same⟩ := known child block found
    rw [hc] at hc'
    cases hc'
    have next : rest.headD v = (value.body.executionPayload range).blockHash := by
      rw [← link child block value found rootFound, ← same]
      exact hp.symm
    cases rest with
    | nil => exact absurd (named _ value rootFound next.symm) (by simpa using unmarked)
    | cons x rest =>
      simp only [List.headD_cons] at next
      subst next
      obtain ⟨out, walked, spec⟩ := ih value rest rootFound rfl hr
      refine ⟨out, ?_, fun first h => ?_⟩
      · rw [firstInvalidBlock_of_parent rootFound (by simpa using unmarked) parentFound parentLower]
        exact walked
      · obtain ⟨above, spec⟩ := spec first h
        exact ⟨ancestor_of_parent lower found above, spec⟩
  | case5 child root b rootFound unmarked p parentFound notLower =>
    exact absurd (lower root b p rootFound parentFound) notLower

/-- What holds of a block and passes to each child holds of each known descendant. -/
private theorem descends_bad (lower : store.ParentsBelow) (bad : Consensus.Root → Prop)
    (step : ∀ (r : Consensus.Root) b p, store.blocks[r]? = some b →
      store.blocks[b.parentRoot]? = some p → bad b.parentRoot → bad r)
    {first : Consensus.Root} {firstBlock : Consensus.ForkedBeaconBlock preset}
    (firstFound : store.blocks[first]? = some firstBlock) (start : bad first) :
    ∀ (n : Nat) (r : Consensus.Root) b, store.blocks[r]? = some b →
      (blockTree lower).parent^[n] (some r) = some first → bad r := by
  intro n
  induction n with
  | zero =>
    intro r b _ h
    cases h
    exact start
  | succ n ih =>
    intro r b found h
    rw [Function.iterate_succ_apply, blockTree_parent_of found] at h
    obtain ⟨p, parentFound⟩ := known_of_ancestor lower firstFound ⟨n, h⟩
    exact step r b p found parentFound (ih _ p parentFound h)

end Bridge

section Main

open EthLib.Consensus.Store

/-- The result, on the lookups of the two block maps. -/
private theorem core {preset : Consensus.Preset} {fork : Fork} {config : Consensus.Config}
    {anchorState : Consensus.BeaconState preset fork}
    {anchorBlock block : Consensus.BeaconBlock preset fork}
    {store : Consensus.Store preset} {optimistic : Consensus.OptimisticStore preset fork}
    {root : Consensus.Root}
    {chain : ChainConfig} {transition : TransitionConfiguration}
    {anchor : Execution.Blocks.RecentBlock} {post : Execution.State.State} {total : Nat}
    {start one next two : Node} {version : Nat} {params : Lean.Json}
    {checked : CheckedBlock version} {status : PayloadStatus} {reason : Option PayloadError}
    -- The forks from Capella to Fulu.
    (capella : .shapella ≤ fork) (range : .bellatrix ≤ fork ∧ fork < .glamsterdam)
    -- From a genuine anchor the beacon node took any blocks, valid payloads and removals before.
    (steps : Consensus.OptimisticStore.Interleaved config anchorState anchorBlock optimistic store)
    -- Premise of the step.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- Premise of the step.
    (genuine : (anchorState.latestExecutionPayloadHeader range).blockHash =
      (anchorBlock.body.executionPayload range).blockHash)
    -- Its execution node, and any other one, start from one block and get their own calls.
    (starts : Node.ofAnchor chain transition anchor post total = some start)
    (reachedOne : Reachable start one) (reachedTwo : Reachable start two)
    -- The beacon node holds a block, and its execution node answers that the payload is invalid.
    (held : store.blocks[root]? = some ⟨fork, block⟩)
    -- Premise of the step.
    (passes : checkNewPayload one.config version params = .ok (.ok checked))
    -- Premise of the step.
    (hashed : checked.block.header.hash = .ok (block.body.executionPayload range).blockHash)
    -- Premise of the step.
    (answer : one.newPayloadStep version params =
      (.ok { payloadStatus := status, reason := reason }, next))
    -- Premise of the step.
    (invalid : status.status = .invalid)
    -- That execution node knows the payload of each block that the beacon node holds.
    (known : ∀ (r : Consensus.Root) (b : Consensus.BeaconBlock preset fork),
      store.blocks[r]? = some ⟨fork, b⟩ →
      (b.body.executionPayload range).blockHash ≠ Vector.replicate 32 0 ∧
      ∃ k, next.blocks[(b.body.executionPayload range).blockHash]? = some k ∧ .paris ≤ k.full.1 ∧
        k.full.2.header.parentHash = (b.body.executionPayload range).parentHash)
    -- Neither execution node knows a block before the starting one.
    (unknownOne : next.blocks[anchor.header.parentHash]? = none)
    -- Premise of the step.
    (unknownTwo : two.blocks[anchor.header.parentHash]? = none) :
    -- The removal succeeds with the latest valid hash of the answer.
    (∃ after kept, store.onInvalidPayload block status.latestValidHash = .ok after ∧
      -- The same holds again for the next invalid payload, after any more steps.
      Consensus.OptimisticStore.Interleaved config anchorState anchorBlock kept after ∧
      -- The block of the invalid payload is gone, and no block that is left builds on it.
      after.blocks[root]? = none ∧
      (∀ (r : Consensus.Root) b, after.blocks[r]? = some b →
        store.blocks[r]? = some b ∧ b.parentRoot ≠ root) ∧
      -- Each block whose payload is valid at either execution node is still there.
      ∀ (r : Consensus.Root) (b : Consensus.BeaconBlock preset fork),
        store.blocks[r]? = some ⟨fork, b⟩ →
        next.validPostState (b.body.executionPayload range).blockHash ≠ none ∨
          two.validPostState (b.body.executionPayload range).blockHash ≠ none →
        after.blocks[r]? = some ⟨fork, b⟩) ∨
    -- Or the two execution nodes know two blocks under one hash, and the two are a collision:
    ∃ (hash : Hash32) (b c : KnownBlock), next.blocks[hash]? = some b ∧
      two.blocks[hash]? = some c ∧
      -- the encodings of the two headers,
      ((∃ x y, Codec.encode b.full.2.header = .ok x ∧ Codec.encode c.full.2.header = .ok y ∧
          IsCollision keccak256 (x, y)) ∨
        -- or a pair that the search over the tries of the two transaction lists returns,
        (∃ xs ys pair, b.full.2.transactions.mapM encodeTransaction = .ok xs ∧
          c.full.2.transactions.mapM encodeTransaction = .ok ys ∧
          findIndexedCollision keccak256 xs ys = some pair ∧ IsCollision keccak256 pair) ∨
        -- or a pair that the search over the tries of the two withdrawal lists returns.
        ∃ (h : .shapella ≤ b.full.1) (h' : .shapella ≤ c.full.1) (xs ys : List ByteArray)
          (pair : ByteArray × ByteArray), (b.full.2.withdrawals h).mapM Codec.encode = .ok xs ∧
          (c.full.2.withdrawals h').mapM Codec.encode = .ok ys ∧
          findIndexedCollision keccak256 xs ys = some pair ∧ IsCollision keccak256 pair) := by
  have sound := sound_of_ofAnchor starts
  have named := consistent_of_ofAnchor starts
  have rOne : Reachable start next := by
    have := Reachable.newPayload version params reachedOne
    rw [answer] at this
    exact this
  obtain ⟨left, cOne, tOne⟩ := sound.reach named rOne
  obtain ⟨right, cTwo, tTwo⟩ := sound.reach named reachedTwo
  have hc : two.config = next.config := reachedTwo.config.trans rOne.config.symm
  by_cases clash : ∃ (hash : Hash32) (b c : KnownBlock), next.blocks[hash]? = some b ∧
      two.blocks[hash]? = some c ∧ Clash b.full c.full
  · exact .inr clash
  refine .inl ?_
  have pair : Pair anchor.header.parentHash start next two :=
    ⟨sound.parents, left, right, cOne, hc, tTwo.trans tOne.symm, unknownOne, unknownTwo,
      fun hash b c hb hd => (one_block left right cOne cTwo hc hb hd).resolve_right
        fun h => clash ⟨hash, b, c, hb, hd, h⟩⟩
  -- The facts of the beacon store.
  have facts := held_of_steps capella range anchorSlot genuine steps
  have lower := facts.linked.parentsBelow
  have single : ∀ (r : Consensus.Root) b, store.blocks[r]? = some b →
      ∃ value : Consensus.BeaconBlock preset fork, b = ⟨fork, value⟩ := fun r b found => by
    obtain ⟨value, same, -⟩ := facts.rooted r b found
    exact ⟨value, same⟩
  have link := facts.link
  have rooted : Serialization.Ssz.SszType.hashTreeRoot block = .ok root := by
    obtain ⟨value, same, hashed'⟩ := facts.rooted root _ held
    cases same
    exact hashed'
  -- The facts of the execution node.
  have grounded := reachedOne.grounded (grounded_of_ofAnchor starts) named
  have groundedNext := rOne.grounded (grounded_of_ofAnchor starts) named
  obtain ⟨entry, hEntry, bad⟩ := known_invalid passes hashed answer invalid
  obtain ⟨rest, v, descent, distinct⟩ := groundedNext.descent _ entry hEntry bad
  have latest : status.latestValidHash =
      latestValidHash next.payloadTree (block.body.executionPayload range).blockHash := by
    obtain ⟨st, lv⟩ := status
    simp only at invalid
    subst invalid
    exact newPayloadStep_latestValidHash grounded passes hashed answer
  -- The first invalid block that the beacon node finds is above the block, and it is invalid.
  have before : fork < .glamsterdam := range.2
  have main : ∃ first, store.onInvalidPayload block status.latestValidHash =
      store.removeDescendants fork first ∧
      (blockTree lower).Ancestor (some first) (some root) ∧
      ∃ value : Consensus.BeaconBlock preset fork, store.blocks[first]? = some ⟨fork, value⟩ ∧
        ∃ c, next.blocks[(value.body.executionPayload range).blockHash]? = some c ∧
          c.validity = .invalid := by
    have finish (h : Hash32) (eq : status.latestValidHash = some h)
        (unmarked : Consensus.marksLatestValid h block = false)
        (names : ∀ (r : Consensus.Root) (b : Consensus.BeaconBlock preset fork),
          store.blocks[r]? = some ⟨fork, b⟩ → (b.body.executionPayload range).blockHash = v →
          Consensus.marksLatestValid h b = true) :
        ∃ first, store.onInvalidPayload block status.latestValidHash =
          store.removeDescendants fork first ∧
          (blockTree lower).Ancestor (some first) (some root) ∧
          ∃ value : Consensus.BeaconBlock preset fork, store.blocks[first]? = some ⟨fork, value⟩ ∧
            ∃ c, next.blocks[(value.body.executionPayload range).blockHash]? = some c ∧
              c.validity = .invalid := by
      obtain ⟨found, walked, spec⟩ := walk_stops range lower single link
        (fun r b hb => by obtain ⟨-, k, hk, -, hp⟩ := known r b hb; exact ⟨k, hk, hp⟩)
        names root block.parentRoot block rest held rfl descent
      rw [eq, onInvalidPayload_of_unnamed before rooted unmarked, walked]
      cases found with
      | none => exact ⟨root, rfl, .refl _, block, held, entry, hEntry, bad⟩
      | some first => exact ⟨first, rfl, spec first rfl⟩
    have nonzero := (known root block held).1
    rcases latest_cases descent distinct groundedNext with hl | ⟨hl, old⟩
    · refine finish v (latest.trans hl) ?_ ?_
      · rw [Bool.eq_false_iff]
        intro marks
        by_cases zero : v = Vector.replicate 32 0
        · rw [zero, Consensus.marksLatestValid_zero range] at marks
          exact nonzero (by rw [marks]; rfl)
        · rw [Consensus.marksLatestValid_of_ne_zero range zero] at marks
          rw [marks] at distinct
          simp at distinct
      · intro r b hb same
        have ne := (known r b hb).1
        rw [same] at ne
        exact (Consensus.marksLatestValid_of_ne_zero range ne).mpr same
    · refine finish ZERO_HASH (latest.trans hl) ?_ ?_
      · rw [Bool.eq_false_iff]
        intro marks
        have marks' := (Consensus.marksLatestValid_zero range).mp marks
        exact nonzero (by rw [marks']; rfl)
      · intro r b hb same
        obtain ⟨-, k, hk, paris, -⟩ := known r b hb
        rw [same] at hk
        exact absurd (old k hk) (Nat.not_lt.mpr paris)
  obtain ⟨first, removal, above, value, firstFound, c, hFirst, hi⟩ := main
  obtain ⟨kept, after, optimisticOk, removed⟩ :=
    steps.removals_ok_of_lt_glamsterdam before anchorSlot first
  have rootGone : after.blocks[root]? = none := by
    rcases removeDescendants_eq removed with ⟨absent, -⟩ | ⟨roots, -, member, rfl⟩
    · rw [Std.TreeMap.contains_eq_isSome_getElem?, firstFound] at absent
      cases absent
    · have contains : store.blocks.contains first := by
        rw [Std.TreeMap.contains_eq_isSome_getElem?, firstFound]
        rfl
      obtain ⟨answer', computed⟩ := descent_checked removed contains held
      have yes := (isAncestor_iff (lower := lower) firstFound rfl computed).mpr above
      subst yes
      have mem := (member root).mpr ⟨by
        rw [Std.TreeMap.contains_eq_isSome_getElem?, held]; rfl, computed⟩
      rw [removeBlocks_blocks]
      simp [mem]
  refine ⟨after, kept, removal.trans removed,
    .invalidatedBefore before steps optimisticOk removed, rootGone,
    fun r b found => ⟨?_, fun same => ?_⟩, ?_⟩
  · exact blocks_of_removeDescendants removed found
  · have := parent_of_removeDescendants lower removed found (parent := ⟨fork, block⟩)
      (by rw [same]; exact held)
    rw [same, rootGone] at this
    cases this
  · intro r b hb valid
    rcases removeDescendants_eq removed with ⟨-, rfl⟩ | ⟨roots, -, member, rfl⟩
    · exact hb
    rw [removeBlocks_blocks]
    by_cases mem : r ∈ roots
    · exfalso
      have computed := ((member r).mp mem).2
      obtain ⟨n, path⟩ := (isAncestor_iff (lower := lower) firstFound rfl computed).mp rfl
      -- No descendant of an invalid block is valid at either execution node.
      have spread := descends_bad lower
        (fun r => ∀ b : Consensus.BeaconBlock preset fork, store.blocks[r]? = some ⟨fork, b⟩ →
          next.validPostState (b.body.executionPayload range).blockHash = none ∧
            two.validPostState (b.body.executionPayload range).blockHash = none)
        (by
          intro r b p found parentFound up b' found'
          rw [found] at found'
          cases found'
          obtain ⟨p, rfl⟩ := single _ p parentFound
          obtain ⟨upOne, upTwo⟩ := up p parentFound
          have joined := link r b' p found parentFound
          obtain ⟨-, k, hk, -, hp⟩ := known r b' found
          obtain ⟨-, q, hq, -, -⟩ := known _ p parentFound
          rw [joined] at hp
          have ne : k.full.2.header.parentHash ≠ anchor.header.parentHash := by
            rw [hp]
            intro same
            rw [same, unknownOne] at hq
            cases hq
          refine ⟨child_not_valid left.parents hk ne (by rw [hp]; exact upOne), ?_⟩
          cases hs : two.validPostState (b'.body.executionPayload range).blockHash with
          | none => rfl
          | some s =>
            obtain ⟨d, hd, -⟩ := validPostState_eq_some_iff.mp hs
            have full := pair.oneBlock _ k d hk hd
            rw [← hs]
            exact child_not_valid right.parents hd (by rw [← full]; exact ne)
              (by rw [← full, hp]; exact upTwo))
        firstFound
        (by
          intro b' found'
          rw [firstFound] at found'
          cases found'
          refine ⟨?_, pair.not_valid cTwo hFirst hi⟩
          cases hs : next.validPostState (value.body.executionPayload range).blockHash with
          | none => rfl
          | some s =>
            obtain ⟨d, hd, hv⟩ := validPostState_eq_some_iff.mp hs
            rw [hFirst] at hd
            cases hd
            rw [hi] at hv
            cases hv)
        n r _ hb path b hb
      rcases valid with h | h
      · exact h spread.1
      · exact h spread.2
    · simp [mem, hb]

end Main

section Final

open EthLib.Consensus.Store

/-- However many payloads turn out invalid, the beacon node can undo each and loses no good block.

The block of the bad payload leaves, with every block on top of it.

A block that this execution node, or any other from the same start, knows as valid stays.

Otherwise the two execution nodes hold two blocks of one hash, a collision of Keccak-256. -/
public theorem _root_.EthLib.Engine.Node.onInvalidPayload_keeps_valid {preset :
    Consensus.Preset} {fork : Fork} {config : Consensus.Config}
    {anchorState : Consensus.BeaconState preset fork}
    {anchorBlock block : Consensus.BeaconBlock preset fork}
    {store : Consensus.Store preset} {optimistic : Consensus.OptimisticStore preset fork}
    {root : Consensus.Root}
    {chain : ChainConfig} {transition : TransitionConfiguration}
    {anchor : Execution.Blocks.RecentBlock} {post : Execution.State.State} {total : Nat}
    {start one next two : Node} {version : Nat} {params : Lean.Json}
    {checked : CheckedBlock version} {status : PayloadStatus} {reason : Option PayloadError}
    -- The forks from Capella to Fulu.
    (capella : .shapella ≤ fork) (range : .bellatrix ≤ fork ∧ fork < .glamsterdam)
    -- From a genuine anchor the beacon node took any blocks, valid payloads and removals before.
    (steps : Consensus.OptimisticStore.Interleaved config anchorState anchorBlock optimistic store)
    -- Premise of the step.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- Premise of the step.
    (genuine : (anchorState.latestExecutionPayloadHeader range).blockHash =
      (anchorBlock.body.executionPayload range).blockHash)
    -- Its execution node, and any other one, start from one block and get their own calls.
    (starts : Node.ofAnchor chain transition anchor post total = some start)
    (reachedOne : Reachable start one) (reachedTwo : Reachable start two)
    -- The beacon node holds a block, and its execution node answers that the payload is invalid.
    (held : store.block root = .ok ⟨fork, block⟩)
    -- Premise of the step.
    (passes : checkNewPayload one.config version params = .ok (.ok checked))
    -- Premise of the step.
    (hashed : checked.block.header.hash = .ok (block.body.executionPayload range).blockHash)
    -- Premise of the step.
    (answer : one.newPayloadStep version params =
      (.ok { payloadStatus := status, reason := reason }, next))
    -- Premise of the step.
    (invalid : status.status = .invalid)
    -- That execution node knows the payload of each block that the beacon node holds.
    (known : ∀ (r : Consensus.Root) (b : Consensus.BeaconBlock preset fork),
      store.block r = .ok ⟨fork, b⟩ →
      (b.body.executionPayload range).blockHash ≠ Vector.replicate 32 0 ∧
      ∃ k, next.blocks.get? (b.body.executionPayload range).blockHash = some k ∧ .paris ≤ k.full.1 ∧
        k.full.2.header.parentHash = (b.body.executionPayload range).parentHash)
    -- Neither execution node knows a block before the starting one.
    (unknownOne : next.blocks.contains anchor.header.parentHash = false)
    -- Premise of the step.
    (unknownTwo : two.blocks.contains anchor.header.parentHash = false) :
    -- The removal succeeds with the latest valid hash of the answer.
    (∃ after kept, store.onInvalidPayload block status.latestValidHash = .ok after ∧
      -- The same holds again for the next invalid payload, after any more steps.
      Consensus.OptimisticStore.Interleaved config anchorState anchorBlock kept after ∧
      -- The block of the invalid payload is gone, and no block that is left builds on it.
      after.blocks.contains root = false ∧
      (∀ (r : Consensus.Root) b, after.block r = .ok b →
        store.block r = .ok b ∧ b.parentRoot ≠ root) ∧
      -- Each block whose payload is valid at either execution node is still there.
      ∀ (r : Consensus.Root) (b : Consensus.BeaconBlock preset fork),
        store.block r = .ok ⟨fork, b⟩ →
        next.validPostState (b.body.executionPayload range).blockHash ≠ none ∨
          two.validPostState (b.body.executionPayload range).blockHash ≠ none →
        after.block r = .ok ⟨fork, b⟩) ∨
    -- Or the two execution nodes know two blocks under one hash, and the two are a collision:
    ∃ (hash : Hash32) (b c : KnownBlock), next.blocks.get? hash = some b ∧
      two.blocks.get? hash = some c ∧
      -- the encodings of the two headers,
      ((∃ x y, Codec.encode b.full.2.header = .ok x ∧ Codec.encode c.full.2.header = .ok y ∧
          IsCollision keccak256 (x, y)) ∨
        -- or a pair that the search over the tries of the two transaction lists returns,
        (∃ xs ys pair, b.full.2.transactions.mapM encodeTransaction = .ok xs ∧
          c.full.2.transactions.mapM encodeTransaction = .ok ys ∧
          findIndexedCollision keccak256 xs ys = some pair ∧ IsCollision keccak256 pair) ∨
        -- or a pair that the search over the tries of the two withdrawal lists returns.
        ∃ (h : .shapella ≤ b.full.1) (h' : .shapella ≤ c.full.1) (xs ys : List ByteArray)
          (pair : ByteArray × ByteArray), (b.full.2.withdrawals h).mapM Codec.encode = .ok xs ∧
          (c.full.2.withdrawals h').mapM Codec.encode = .ok ys ∧
          findIndexedCollision keccak256 xs ys = some pair ∧ IsCollision keccak256 pair) := by
  have gone {s : Consensus.Store preset} {x : Consensus.Root} :
      s.blocks.contains x = false ↔ s.blocks[x]? = none := by
    rw [Std.TreeMap.contains_eq_isSome_getElem?]
    cases s.blocks[x]? <;> simp
  have fresh {n : Node} {x : Hash32} (h : n.blocks.contains x = false) :
      n.blocks[x]? = none := by
    rw [Std.TreeMap.contains_eq_isSome_getElem?] at h
    cases e : n.blocks[x]? with
    | none => rfl
    | some _ => simp [e] at h
  rcases core capella range steps anchorSlot genuine starts reachedOne
    reachedTwo (block_ok_iff.mp held) passes hashed answer invalid
    (fun r b hb => known r b (block_ok_iff.mpr hb)) (fresh unknownOne) (fresh unknownTwo) with
    ⟨after, optimistic', ok, again, out, kept, valid⟩ | clash
  · exact .inl ⟨after, optimistic', ok, again, gone.mpr out,
      fun r b hb => ⟨block_ok_iff.mpr (kept r b (block_ok_iff.mp hb)).1,
        (kept r b (block_ok_iff.mp hb)).2⟩,
      fun r b hb v => block_ok_iff.mpr (valid r b (block_ok_iff.mp hb) v)⟩
  · exact .inr clash

end Final

end Part4


end InvalidPayloadUndo

end EthLib.Engine.Node
