module

public import EthLib.Engine.Proofs.Node.Ancestry
public import EthLib.Execution.Proofs.Blocks.Roots
import all EthLib.Engine.Proofs.Node.Proposal
import EthLib.Execution.Proofs.Blocks.Header

/-!
# Proofs: execution node recovery on a valid chain

From any history, feeding an execution node the payloads of a valid chain never returns invalid.

One forkchoice update naming the tip then settles as valid with every post-state along the chain.

Otherwise the node met a Keccak-256 collision on a header or body trie.
-/

@[expose] public section

namespace EthLib.Engine

open EthLib EthLib.Base EthLib.Cryptography EthLib.Execution EthLib.Execution.Blocks
open EthLib.Execution.Transactions EthLib.Serialization.Rlp EthLib.Engine.Node

section ChainRecovery

open EthLib EthLib.Base EthLib.Engine EthLib.Engine.Node
open EthLib.Execution.Blocks
open EthLib.Execution.Transactions (Transaction encodeTransaction)
open EthLib.Cryptography.Hash (IsCollision)
open EthLib.Cryptography.Hash.Keccak (keccak256)
open EthLib.Cryptography.Kzg (TrustedSetup)
open EthLib.Serialization.Rlp (Codec)

private abbrev AnyBlock := (fork : Fork) × Block fork Transaction

section Nodes

variable {start node later one two : Node} {root hash : Hash32} {version : Nat} {params : Lean.Json}

/-! ## A later node keeps what is settled -/

private theorem Keeps.trans {a b c : Node} (h : Keeps a b) (k : Keeps b c) : Keeps a c :=
  ⟨fun hb ha => k.lookup (h.lookup hb ha) ha, fun hn => h.lookup_eq_none (k.lookup_eq_none hn),
    k.config.trans h.config⟩

private theorem keeps_of_blocks (hb : later.blocks = node.blocks)
    (hc : later.config = node.config) :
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

private theorem fails_of_invalid {transition : TransitionConfiguration} {total : Nat}
    {chain : BlockChain}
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
private def Asked (config : ChainConfig) (version : Nat) (params : Lean.Json)
    (block : AnyBlock) : Prop :=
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
private def Ran (root : Hash32) (node : Node) (block : AnyBlock)
    (after : Execution.State.State) : Prop :=
  ∃ (m : Node) (post : Execution.State.State), Keeps m node ∧ m.transition = node.transition ∧
    m.ValidParents root ∧ m.validPostState block.2.header.parentHash = some post ∧
    (∀ q, (m.chainAt block.2.header.parentHash post).recent.getLast? = some q →
      passesTerminalCheck m.transition (m.totalDifficulty block.2.header.parentHash) q = true) ∧
    stateTransition (m.chainAt block.2.header.parentHash post) block.2 false = .ok after

private theorem Ran.keep {block : AnyBlock} {after : Execution.State.State}
    (h : Ran root node block after)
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

private theorem Grown.keep {l : List Hash32} (h : Grown root start node l hash)
    (k : Keeps node later)
    (ht : later.transition = node.transition) : Grown root start later l hash := by
  induction h with
  | anchor hb hv => exact .anchor hb hv
  | child _ fresh hb hv hp asked ran ih =>
    refine .child ih fresh (k.lookup hb (by simp [hv, Validity.isAccepted])) hv hp ?_
      (ran.keep k ht)
    rw [k.config]
    exact asked

/-- Each block of the list is known as valid. -/
private theorem Grown.valid {l : List Hash32} (h : Grown root start node l hash)
    (k : Keeps start node) :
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

private theorem Sound.recordBlock {b : KnownBlock}
    -- The node is sound before recording a fresh block.
    (h : Sound root start node) (fresh : Fresh node hash)
    -- Valid entries carry provenance and a valid parent state.
    (valid : ∀ post, b.validity = .valid post → b.powTotalDifficulty = none ∧
      (∃ v p, Asked node.config v p b.full) ∧ Ran root node b.full post ∧
        ∃ s, node.validPostState b.full.2.header.parentHash = some s)
    -- Accepted entries were asked and know their parent.
    (accepted : ∀ v p, b.validity = .accepted v p → Asked node.config v p b.full ∧
      node.blocks[b.full.2.header.parentHash]? ≠ none)
    -- Invalid entries were asked and carry blame provenance.
    (invalid : b.validity = .invalid →
      (∃ v p, Asked node.config v p b.full) ∧ Blamed root node b.full) :
    -- Recording the block preserves soundness.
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
            | error e => simp [storeBuild, hI, hP, hA, hV, hB]; split <;> rfl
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
    -- The payload passes Engine API checks.
    (h : checkNewPayload config version params = .ok (.ok checked)) :
    -- The active fork matches the checked block fork.
    config.activeFork checked.block.header.number checked.block.header.timestamp.toNat =
        some checked.fork ∧
      -- Post-merge blocks carry no ommers.
      checked.block.ommers = [] ∧
      -- The transactions root matches the header.
      transactionsRoot checked.block.transactions = .ok checked.block.header.transactionsRoot ∧
      -- From Shapella the withdrawals root matches the header.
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
private theorem executeOn_valid {block : AnyBlock} {s after : Execution.State.State}
    {q : KnownBlock}
    -- The payload passed Engine API checks.
    (asked : Asked node.config version params block)
    -- The parent block is known to the node.
    (hq : node.blocks[block.2.header.parentHash]? = some q)
    -- The parent header hashes to the parent hash.
    (hash' : q.toRecentBlock.header.hash = .ok block.2.header.parentHash)
    -- The parent chain passes the terminal check.
    (term : ∀ q, (node.chainAt block.2.header.parentHash s).recent.getLast? = some q →
      passesTerminalCheck node.transition
        (node.totalDifficulty block.2.header.parentHash) q = true)
    -- Running the block on the parent chain produces the post-state.
    (run : stateTransition (node.chainAt block.2.header.parentHash s) block.2 false = .ok after) :
    -- Executing the payload returns valid and records the block with its post-state.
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
private theorem Pair.update (p : Pair root start one two) {l : List Hash32}
    {state : ForkchoiceState}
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
    {reason : Option PayloadError} {next : Node}
    -- The payload passes Engine API checks.
    (hCheck : checkNewPayload node.config version params = .ok (.ok checked))
    -- The checked block header hashes to `hash`.
    (hHash : checked.block.header.hash = .ok hash)
    -- The step returns the given payload status.
    (h : node.newPayloadStep version params =
      (.ok { payloadStatus := status, reason := reason }, next))
    -- The returned status is invalid.
    (hi : status.status = .invalid) :
    -- The updated node records the block as invalid.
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

end Nodes

section Chain

/-- A valid chain of `n` payloads from the anchor, with the requests that carry them. -/
private structure Feed (config : ChainConfig) (transition : TransitionConfiguration)
    (anchor : RecentBlock)
    (start : Node) (n : Nat) (V : Nat → Nat) (P : Nat → Lean.Json)
    (C : (i : Nat) → CheckedBlock (V i)) (H : Nat → Hash32) (chain : Nat → BlockChain) :
    Prop where
  paris : .paris ≤ anchor.fork
  starts : ∃ total, Node.ofAnchor config transition anchor (chain 0).state total = some start
  first : anchor.header.hash = .ok (H 0)
  base : chain 0 = { config, state := (chain 0).state, recent := [anchor] }
  check : ∀ i < n, checkNewPayload config (V i) (P i) = .ok (.ok (C i))
  hash : ∀ i < n, (C i).block.header.hash = .ok (H (i + 1))
  run : ∀ i < n, stateTransition (chain i) (C i).block false = .ok (chain (i + 1)).state
  next : ∀ i < n, chain (i + 1) = (chain i).addBlock (C i).block (chain (i + 1)).state

variable {config : ChainConfig} {transition : TransitionConfiguration} {anchor : RecentBlock}
  {start : Node} {n : Nat} {V : Nat → Nat} {P : Nat → Lean.Json}
  {C : (i : Nat) → CheckedBlock (V i)} {H : Nat → Hash32} {chain : Nat → BlockChain}

/-- The block of a payload, as a node keeps it once it is valid. -/
private def entry (C : (i : Nat) → CheckedBlock (V i)) (chain : Nat → BlockChain)
    (i : Nat) : KnownBlock :=
  ⟨⟨(C i).fork, (C i).block⟩, none, .valid (chain (i + 1)).state⟩

/-- The recent block at a height of the chain. -/
private def recentAt (anchor : RecentBlock) (C : (i : Nat) → CheckedBlock (V i)) : Nat → RecentBlock
  | 0 => anchor
  | i + 1 => ⟨(C i).fork, (C i).block.header, (C i).block.ommers⟩

/-- A node that knows the first blocks of the chain, and nothing else. -/
private def alone (start : Node) (C : (i : Nat) → CheckedBlock (V i)) (H : Nat → Hash32)
    (chain : Nat → BlockChain) : Nat → Node
  | 0 => start
  | i + 1 => (alone start C H chain i).recordBlock (H (i + 1)) (entry C chain i)

private theorem start_shape (f : Feed config transition anchor start n V P C H chain) :
    start.config = config ∧ start.transition = transition ∧
      ∃ b, start.blocks[H 0]? = some b ∧ b.toRecentBlock = anchor ∧ b.powTotalDifficulty = none ∧
        b.validity = .valid (chain 0).state ∧
        ∀ (x : Hash32) c, start.blocks[x]? = some c → x = H 0 := by
  obtain ⟨total, h⟩ := f.starts
  unfold ofAnchor at h
  have hp : ¬ anchor.fork < .paris := by
    have := f.paris
    exact Nat.not_lt.mpr this
  cases hc : commitsToEmptyBody anchor with
  | false => simp [f.first, hc, Except.toOption] at h
  | true =>
    simp only [f.first, hc, Except.toOption, hp, ↓reduceIte, Option.bind_eq_bind,
      Option.bind_some, Option.pure_def, Option.some.injEq] at h
    subst h
    refine ⟨rfl, rfl, _, Std.TreeMap.getElem?_insert_self, rfl, rfl, rfl, fun x c hx => ?_⟩
    rcases Decidable.em (x = H 0) with rfl | hne
    · rfl
    · have : (∅ : ByHash KnownBlock)[x]? = some c := by
        rw [← hx, Std.TreeMap.getElem?_insert]
        simp [Ne.symm hne]
      simp at this

/-! ## The chain of the payloads -/

private theorem range_reverse (i : Nat) :
    (List.range (i + 1)).reverse = i :: (List.range i).reverse := by
  simp [List.range_succ]

/-- The last blocks of a chain after one more block, as the first ones of the reversed chain. -/
private theorem window {α : Type} (k : Nat) (l : List α) (x : α) :
    ((l.take (k + 1)).reverse ++ [x]).drop (((l.take (k + 1)).reverse ++ [x]).length - (k + 1)) =
      ((x :: l).take (k + 1)).reverse := by
  rw [List.take_succ_cons, List.reverse_cons]
  by_cases h : l.length ≤ k
  · rw [List.take_of_length_le (by omega), List.take_of_length_le h]
    simp [show l.length + 1 - (k + 1) = 0 by omega]
  · have len : (l.take (k + 1)).length = k + 1 := by simp; omega
    have cut : l.take (k + 1) = l.take k ++ [l[k]'(by omega)] := by simp
    simp only [List.length_append, List.length_reverse, len, List.length_singleton,
      Nat.add_sub_cancel_left]
    rw [cut, List.reverse_append]
    rfl

private theorem Feed.recent (f : Feed config transition anchor start n V P C H chain) :
    ∀ i ≤ n, (chain i).recent =
      (((List.range (i + 1)).reverse.take 255).map (recentAt anchor C)).reverse := by
  intro i
  induction i with
  | zero =>
    intro _
    rw [f.base]
    simp [recentAt]
  | succ i ih =>
    intro hi
    rw [f.next i hi]
    simp only [BlockChain.addBlock]
    rw [ih (by omega), range_reverse (i + 1), List.map_take, List.map_take, List.map_cons]
    exact window 254 _ _

private theorem Feed.config_eq (f : Feed config transition anchor start n V P C H chain) :
    ∀ i ≤ n, chain i = { config, state := (chain i).state, recent := (chain i).recent } := by
  intro i
  induction i with
  | zero => intro _; rw [f.base]
  | succ i ih =>
    intro hi
    rw [f.next i hi]
    simp only [BlockChain.addBlock]
    rw [ih (by omega)]

private theorem Feed.last (f : Feed config transition anchor start n V P C H chain) {i : Nat}
    (hi : i ≤ n) : (chain i).recent.getLast? = some (recentAt anchor C i) := by
  rw [f.recent i hi, range_reverse, List.getLast?_reverse]
  rfl

private theorem Feed.hashAt (f : Feed config transition anchor start n V P C H chain) {i : Nat}
    (hi : i ≤ n) : (recentAt anchor C i).header.hash = .ok (H i) := by
  cases i with
  | zero => exact f.first
  | succ i => exact f.hash i hi

private theorem Feed.link (f : Feed config transition anchor start n V P C H chain) {i : Nat}
    (hi : i < n) : (C i).block.header.parentHash = H i ∧
      (C i).block.header.number = (recentAt anchor C i).header.number + 1 := by
  obtain ⟨steps, _⟩ := stateTransition_steps (f.run i hi)
  obtain ⟨p, hl, hn, hh⟩ := checkBlock_link steps.checksOk
  rw [f.last (by omega)] at hl
  cases hl
  rw [f.hashAt (by omega)] at hh
  exact ⟨(Except.ok.inj hh).symm, hn⟩

private theorem Feed.number (f : Feed config transition anchor start n V P C H chain) :
    ∀ i ≤ n, (recentAt anchor C i).header.number = anchor.header.number + i := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    have := (f.link (i := i) hi).2
    rw [ih (by omega)] at this
    simp only [recentAt]
    omega

/-- Every block of the chain is of Paris or later. -/
private theorem Feed.paris_at (f : Feed config transition anchor start n V P C H chain) :
    ∀ {i : Nat}, i ≤ n → .paris ≤ (recentAt anchor C i).fork := by
  intro i
  induction i with
  | zero => intro _; exact f.paris
  | succ i ih =>
    intro hi
    obtain ⟨p, hl, hf⟩ := stateTransition_parent (f.run i hi)
    rw [f.last (by omega)] at hl
    cases hl
    exact Nat.le_trans (ih (by omega)) hf

/-- Two headers of one hash with different numbers give a collision. -/
private theorem header_clash {hash : Hash32} {a b : AnyBlock} (ha : a.2.header.hash = .ok hash)
    (hb : b.2.header.hash = .ok hash) (hn : a.2.header.number ≠ b.2.header.number) : Clash a b := by
  obtain ⟨x, encA, kA⟩ := Header.hash_eq_ok_iff.mp ha
  obtain ⟨y, encB, kB⟩ := Header.hash_eq_ok_iff.mp hb
  refine .inl ⟨x, y, encA, encB, fun hxy => ?_, kA.trans kB.symm⟩
  simp only at hxy
  subst hxy
  exact hn (number_time encA encB).1

/-! ## The node that knows this chain and nothing else -/

/-- The hashes of the chain up to a height are distinct. -/
private def Distinct (H : Nat → Hash32) (i : Nat) : Prop := ∀ a b, a < b → b ≤ i → H a ≠ H b

private theorem Distinct.mono {i j : Nat} (h : Distinct H i) (le : j ≤ i) : Distinct H j :=
  fun a b hab hb => h a b hab (by omega)

/-- What the node of the first blocks of the chain knows. -/
private structure Ref (H : Nat → Hash32) (root : Hash32) (config : ChainConfig)
    (transition : TransitionConfiguration)
    (anchor : RecentBlock) (start : Node) (C : (i : Nat) → CheckedBlock (V i))
    (chain : Nat → BlockChain) (i : Nat) (node : Node) : Prop where
  sound : Sound root start node
  consistent : node.Consistent
  config_eq : node.config = config
  transition_eq : node.transition = transition
  known : ∀ j ≤ i, ∃ b, node.blocks[H j]? = some b ∧ b.toRecentBlock = recentAt anchor C j ∧
    b.powTotalDifficulty = none ∧ b.validity = .valid (chain j).state ∧
    ∀ k, j = k + 1 → b = entry C chain k
  only : ∀ (x : Hash32) c, node.blocks[x]? = some c → ∃ j ≤ i, x = H j

private theorem Ref.walk {root : Hash32} {i : Nat} {node : Node}
    (f : Feed config transition anchor start n V P C H chain)
    (r : Ref H root config transition anchor start C chain i node) (hi : i ≤ n)
    (unknown : anchor.header.parentHash = root) (none : node.blocks[root]? = none) :
    ∀ j ≤ i, ∀ m, ancestors node.payloadTree m (H j) =
      ((List.range (j + 1)).reverse.take m).map H := by
  intro j
  induction j with
  | zero =>
    intro _ m
    obtain ⟨b, hb, hr, -⟩ := r.known 0 (by omega)
    cases m with
    | zero => rfl
    | succ m =>
      simp only [ancestors, payloadTree_lookup, hb, Option.map_some]
      have : b.toKnownPayload.parentHash = root := by
        simp only [KnownBlock.toKnownPayload]
        rw [hr]
        exact unknown
      rw [this]
      cases m <;> simp [ancestors, payloadTree_lookup, none]
  | succ j ih =>
    intro hj m
    obtain ⟨b, hb, hr, -⟩ := r.known (j + 1) hj
    cases m with
    | zero => rfl
    | succ m =>
      simp only [ancestors, payloadTree_lookup, hb, Option.map_some]
      have : b.toKnownPayload.parentHash = H j := by
        simp only [KnownBlock.toKnownPayload]
        rw [hr]
        exact (f.link (i := j) (by omega)).1
      rw [this, ih (by omega), range_reverse (j + 1)]
      rfl

private theorem Ref.chainAt {root : Hash32} {i : Nat} {node : Node}
    (f : Feed config transition anchor start n V P C H chain)
    (r : Ref H root config transition anchor start C chain i node) (hi : i ≤ n)
    (unknown : anchor.header.parentHash = root) (none : node.blocks[root]? = none) {j : Nat}
    (hj : j ≤ i) : node.chainAt (H j) (chain j).state = chain j := by
  rw [f.config_eq j (by omega), f.recent j (by omega)]
  simp only [Node.chainAt, recentTo, r.config_eq, r.walk f hi unknown none j hj]
  congr 2
  rw [List.filterMap_map, ← List.filterMap_eq_map]
  refine EthLib.Base.filterMap_congr fun k hk => ?_
  have : k < j + 1 := by
    have := List.mem_of_mem_take hk
    simpa using this
  obtain ⟨b, hb, hr, -⟩ := r.known k (by omega)
  simp [hb, hr]

/-- Each block of the chain extends the node of the blocks before it. -/
private theorem ref_of_distinct (f : Feed config transition anchor start n V P C H chain) :
    ∀ i ≤ n, Distinct H i → (∀ j ≤ i, H j ≠ anchor.header.parentHash) →
      Ref H anchor.header.parentHash config transition anchor start C chain i
        (alone start C H chain i) := by
  intro i
  obtain ⟨hc, ht, b₀, hb₀, hr₀, hp₀, hv₀, only₀⟩ := start_shape f
  obtain ⟨total, starts⟩ := f.starts
  induction i with
  | zero =>
    intro _ _ _
    refine ⟨sound_of_ofAnchor starts, consistent_of_ofAnchor starts, hc, ht, fun j hj => ?_,
      fun x c hx => ⟨0, by omega, only₀ x c hx⟩⟩
    obtain rfl : j = 0 := by omega
    exact ⟨b₀, hb₀, hr₀, hp₀, hv₀, fun k hk => by omega⟩
  | succ i ih =>
    intro hi distinct roots
    have r := ih (by omega) (distinct.mono (by omega)) (fun j hj => roots j (by omega))
    have none : (alone start C H chain i).blocks[anchor.header.parentHash]? = none := by
      cases h : (alone start C H chain i).blocks[anchor.header.parentHash]? with
      | none => rfl
      | some c =>
        obtain ⟨j, hj, e⟩ := r.only _ c h
        exact absurd e.symm (roots j (by omega))
    have fresh : Fresh (alone start C H chain i) (H (i + 1)) := by
      intro c hx
      obtain ⟨j, hj, e⟩ := r.only _ c hx
      exact absurd e.symm (distinct j (i + 1) (by omega) (by omega))
    have link := (f.link (i := i) hi).1
    obtain ⟨b, hb, hbr, hbp, hbv, -⟩ := r.known i (by omega)
    have valid : (alone start C H chain i).validPostState (C i).block.header.parentHash =
        some (chain i).state := by
      rw [link]
      exact validPostState_eq_some_iff.mpr ⟨b, hb, hbv⟩
    have at' := r.chainAt f (by omega) rfl none (j := i) (by omega)
    have term : ∀ q, ((alone start C H chain i).chainAt (C i).block.header.parentHash
        (chain i).state).recent.getLast? = some q →
        passesTerminalCheck (alone start C H chain i).transition
          ((alone start C H chain i).totalDifficulty (C i).block.header.parentHash) q = true := by
      intro q hq
      rw [link, at', f.last (by omega)] at hq
      cases hq
      have : .paris ≤ (recentAt anchor C i).fork := f.paris_at (by omega)
      simp [passesTerminalCheck, this]
    refine ⟨r.sound.recordBlock fresh (fun s hs => ?_) (fun _ _ hv => by cases hv)
      (fun hv => by cases hv), ?_, r.config_eq, r.transition_eq, fun j hj => ?_, fun x c hx => ?_⟩
    · cases hs
      refine ⟨rfl, ⟨V i, P i, C i, by rw [r.config_eq]; exact f.check i hi, rfl⟩,
        ⟨_, _, Keeps.refl _, rfl, r.sound.parents, valid, term, ?_⟩, _, valid⟩
      change stateTransition (Node.chainAt _ (C i).block.header.parentHash _) (C i).block _ = _
      rw [link, at']
      exact f.run i hi
    · intro x c hx
      by_cases hne : x = H (i + 1)
      · subst hne
        rw [alone, recorded] at hx
        cases hx
        exact ⟨f.hash i hi, .inl (f.paris_at (i := i + 1) hi)⟩
      · rw [alone, recordBlock_lookup_of_ne _ _ hne] at hx
        exact r.consistent x c hx
    · by_cases e : j = i + 1
      · subst e
        exact ⟨entry C chain i, recorded _ _ _, rfl, rfl, rfl, fun k hk => by cases hk; rfl⟩
      · obtain ⟨c, hx, rest⟩ := r.known j (by omega)
        refine ⟨c, ?_, rest⟩
        rw [alone, recordBlock_lookup_of_ne _ _ (distinct j (i + 1) (by omega) (by omega))]
        exact hx
    · by_cases hne : x = H (i + 1)
      · exact ⟨i + 1, Nat.le_refl _, hne⟩
      · rw [alone, recordBlock_lookup_of_ne _ _ hne] at hx
        obtain ⟨j, hj, e⟩ := r.only x c hx
        exact ⟨j, by omega, e⟩

/-- A node knows, under the hash of a payload of the chain, a block that clashes with it. -/
private def Bad (n : Nat) (C : (i : Nat) → CheckedBlock (V i)) (H : Nat → Hash32)
    (node : Node) : Prop :=
  ∃ i < n, ∃ c, node.blocks[H (i + 1)]? = some c ∧ Clash ⟨(C i).fork, (C i).block⟩ c.full

/-- What every node on the way satisfies, whatever calls it got. -/
private structure Way (config : ChainConfig) (transition : TransitionConfiguration) (root : Hash32)
    (start node : Node) : Prop where
  sound : Sound root start node
  consistent : node.Consistent
  config_eq : node.config = config
  transition_eq : node.transition = transition
  unknown : node.blocks[root]? = none

private theorem way_of_reachable {node : Node}
    (f : Feed config transition anchor start n V P C H chain) (r : Reachable start node)
    (unknown : node.blocks[anchor.header.parentHash]? = none) :
    Way config transition anchor.header.parentHash start node := by
  obtain ⟨hc, ht, -⟩ := start_shape f
  obtain ⟨total, starts⟩ := f.starts
  obtain ⟨s, c, t⟩ := (sound_of_ofAnchor starts).reach (consistent_of_ofAnchor starts) r
  exact ⟨s, c, r.config.trans hc, t.trans ht, unknown⟩

/-- Under a hash of the chain, a node without a clash knows the block of the chain. -/
private theorem full_eq {node : Node} (f : Feed config transition anchor start n V P C H chain)
    (w : Way config transition anchor.header.parentHash start node) (good : ¬ Bad n C H node)
    {i : Nat} (hi : i < n) (ne : H (i + 1) ≠ H 0) {c : KnownBlock}
    (hc : node.blocks[H (i + 1)]? = some c) : c.full = ⟨(C i).fork, (C i).block⟩ := by
  obtain ⟨-, -, b₀, hb₀, -, -, -, only₀⟩ := start_shape f
  rcases w.sound.origin hc with ⟨d, s, hd, -⟩ | ⟨v, p, x, asked, full⟩
  · exact absurd (only₀ _ d hd) ne
  · rw [w.config_eq] at asked
    have hx := (w.consistent _ c hc).1
    obtain ⟨blk, pow, vv⟩ := c
    simp only at full
    subst full
    rcases same_or_clash (f.check i hi) asked (f.hash i hi) hx with e | clash
    · exact e.symm
    · exact absurd ⟨i, hi, _, hc, clash⟩ good

/-- The anchor stays in every node. -/
private theorem anchor_kept {node : Node} (f : Feed config transition anchor start n V P C H chain)
    (w : Way config transition anchor.header.parentHash start node) :
    ∃ b, start.blocks[H 0]? = some b ∧ node.blocks[H 0]? = some b ∧ b.toRecentBlock = anchor := by
  obtain ⟨-, -, b₀, hb₀, hr, -, hv, -⟩ := start_shape f
  exact ⟨b₀, hb₀, w.sound.base.lookup hb₀ (by simp [hv, Validity.isAccepted]), hr⟩

/-- A hash that comes twice in the chain gives a clash in a node that knows it. -/
private theorem distinct_of_known {node : Node}
    (f : Feed config transition anchor start n V P C H chain)
    (w : Way config transition anchor.header.parentHash start node) (good : ¬ Bad n C H node)
    {i : Nat} (hi : i ≤ n) (known : ∀ j ≤ i, node.blocks[H j]? ≠ none) : Distinct H i := by
  intro a b hab hb e
  obtain ⟨b, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, by omega⟩
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp (known (b + 1) hb)
  have hash := (w.consistent _ c hc).1
  have number : c.full.2.header.number = (recentAt anchor C a).header.number := by
    cases a with
    | zero =>
      obtain ⟨b₀, -, hb₀, hr⟩ := anchor_kept f w
      rw [e, hc] at hb₀
      cases hb₀
      exact congrArg (·.header.number) hr
    | succ a =>
      have hc' := hc
      rw [← e] at hc'
      by_cases z : H (a + 1) = H 0
      · obtain ⟨b₀, -, hb₀, hr⟩ := anchor_kept f w
        rw [← z, hc'] at hb₀
        cases hb₀
        refine absurd ⟨a, by omega, c, hc', header_clash (f.hash a (by omega)) (by
          rw [e]; exact hash) ?_⟩ good
        have h₁ := f.number (a + 1) (by omega)
        have h₂ : c.full.2.header.number = anchor.header.number :=
          congrArg (·.header.number) hr
        simp only [recentAt] at h₁
        rw [h₁, h₂]
        omega
      · rw [full_eq f w good (by omega) z hc']
        rfl
  refine good ⟨b, by omega, c, hc, header_clash (f.hash b (by omega)) hash ?_⟩
  have h₁ := f.number (b + 1) (by omega)
  have h₂ := f.number a (by omega)
  simp only [recentAt] at h₁
  rw [h₁, number, h₂]
  omega

/-- The node of the chain alone and a node on the way, side by side. -/
private theorem pair_of {node : Node} (f : Feed config transition anchor start n V P C H chain)
    (w : Way config transition anchor.header.parentHash start node) (good : ¬ Bad n C H node)
    {i : Nat} (hi : i ≤ n) (known : ∀ j ≤ i, node.blocks[H j]? ≠ none) :
    Ref H anchor.header.parentHash config transition anchor start C chain i
        (alone start C H chain i) ∧
      Pair anchor.header.parentHash start (alone start C H chain i) node := by
  have distinct := distinct_of_known f w good hi known
  have roots : ∀ j ≤ i, H j ≠ anchor.header.parentHash := fun j hj e =>
    known j hj (by rw [e]; exact w.unknown)
  have r := ref_of_distinct f i hi distinct roots
  obtain ⟨total, starts⟩ := f.starts
  refine ⟨r, (sound_of_ofAnchor starts).parents, r.sound, w.sound, r.consistent,
    w.config_eq.trans r.config_eq.symm, w.transition_eq.trans r.transition_eq.symm, ?_, w.unknown,
    fun x b c hb hc => ?_⟩
  · cases h : (alone start C H chain i).blocks[anchor.header.parentHash]? with
    | none => rfl
    | some c =>
      obtain ⟨j, hj, e⟩ := r.only _ c h
      exact absurd e.symm (roots j hj)
  · obtain ⟨j, hj, rfl⟩ := r.only x b hb
    cases j with
    | zero =>
      obtain ⟨b₀, hs, hb₀, -⟩ := anchor_kept f w
      obtain ⟨-, -, b₁, hs₁, -, -, hv, -⟩ := start_shape f
      have := r.sound.base.lookup hs₁ (by simp [hv, Validity.isAccepted])
      rw [hs] at hs₁
      cases hs₁
      rw [hb] at this
      rw [hc] at hb₀
      cases this
      cases hb₀
      rfl
    | succ j =>
      obtain ⟨b', hb', -, -, -, he⟩ := r.known (j + 1) hj
      rw [hb] at hb'
      cases hb'
      rw [he j rfl, full_eq f w good (by omega)
        (distinct 0 (j + 1) (by omega) hj).symm hc]
      rfl

/-- A block of the chain that the node has judged is valid there, with the state of the chain. -/
private theorem judged {node : Node} (f : Feed config transition anchor start n V P C H chain)
    (w : Way config transition anchor.header.parentHash start node) (good : ¬ Bad n C H node)
    {i : Nat} (hi : i ≤ n) (known : ∀ j ≤ i, node.blocks[H j]? ≠ none) {c : KnownBlock}
    (hc : node.blocks[H i]? = some c) (settled : c.validity.isAccepted = false) :
    c.validity = .valid (chain i).state ∧ node.chainAt (H i) (chain i).state = chain i := by
  obtain ⟨r, p⟩ := pair_of f w good hi known
  obtain ⟨b, hb, -, -, hv, -⟩ := r.known i (Nat.le_refl _)
  obtain ⟨l, grown⟩ := r.sound.valid _ b _ hb hv
  have same := p.agree grown c hc settled
  obtain ⟨d, _, h₁, h₂, _, _⟩ := id same
  rw [hb] at h₁
  rw [hc] at h₂
  cases h₁
  cases h₂
  exact ⟨hv, (same.chainAt p.config _).trans (r.chainAt f hi rfl p.unknownOne (Nat.le_refl _))⟩

/-- The payload after a known part of the chain is recorded, whatever its answer. -/
private theorem records {node : Node} (f : Feed config transition anchor start n V P C H chain)
    (w : Way config transition anchor.header.parentHash start node) (good : ¬ Bad n C H node)
    {i : Nat} (hi : i < n) (known : ∀ j ≤ i, node.blocks[H j]? ≠ none) :
    (node.newPayloadStep (V i) (P i)).2.blocks[H (i + 1)]? ≠ none := by
  have check : checkNewPayload node.config (V i) (P i) = .ok (.ok (C i)) := by
    rw [w.config_eq]; exact f.check i hi
  have link := (f.link hi).1
  obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp (known i (Nat.le_refl _))
  have put (b : KnownBlock) : (node.recordBlock (H (i + 1)) b).blocks[H (i + 1)]? ≠ none := by
    rw [recorded]; simp
  have run (fresh : Fresh node (H (i + 1))) :
      (node.newPayloadStep (V i) (P i)).2.blocks[H (i + 1)]? ≠ none := by
    rw [newPayloadStep_of_fresh check (f.hash i hi) fresh]
    have hp : node.blocks[(C i).block.header.parentHash]? = some q := by rw [link]; exact hq
    obtain ⟨blk, pow, v⟩ := q
    cases v with
    | accepted v' p' => simp only [Node.newPayloadOnParent, hp]; exact put _
    | invalid => simp only [Node.newPayloadOnParent, hp]; exact put _
    | valid post =>
      by_cases hh : (C i).block.header.parentHash = node.forkchoice.headBlockHash
      · simp only [Node.newPayloadOnParent, hp, ite_eq_left hh]
        obtain ⟨hv, hchain⟩ := judged f w good (Nat.le_of_lt hi) known hq rfl
        cases hv
        rw [executeOn_valid (block := ⟨(C i).fork, (C i).block⟩) (after := (chain (i + 1)).state)
          ⟨C i, check, rfl⟩ hp (w.consistent _ _ hp).1 ?_ ?_]
        · exact put _
        · intro q hl
          change (node.chainAt (C i).block.header.parentHash _).recent.getLast? = _ at hl
          rw [link, hchain, f.last (Nat.le_of_lt hi)] at hl
          cases hl
          have : .paris ≤ (recentAt anchor C i).fork := f.paris_at (Nat.le_of_lt hi)
          simp [passesTerminalCheck, this]
        · change stateTransition (node.chainAt (C i).block.header.parentHash _) _ _ = _
          rw [link, hchain]
          exact f.run i hi
      · simp only [Node.newPayloadOnParent, hp, ite_eq_right hh]; exact put _
  cases hk : node.blocks[H (i + 1)]? with
  | none => exact run fun c hc => by rw [hk] at hc; cases hc
  | some b =>
    obtain ⟨blk, pow, v⟩ := b
    cases v with
    | accepted v' p' => exact run (fresh_of hk rfl)
    | valid post => simp only [Node.newPayloadStep, check, f.hash i hi, hk]; simp
    | invalid => simp only [Node.newPayloadStep, check, f.hash i hi, hk]; simp

private theorem reach_trans {x y z : Node} (h : Reachable x y) (k : Reachable y z) :
    Reachable x z := by
  induction k with
  | refl => exact h
  | newPayload v p _ ih => exact .newPayload v p ih
  | forkchoiceUpdated v p _ ih => exact .forkchoiceUpdated v p ih
  | forkchoiceUpdatedBuild b v p _ ih => exact .forkchoiceUpdatedBuild b v p ih
  | getPayload s v i _ ih => exact .getPayload s v i ih
  | adoptCustody c _ ih => exact .adoptCustody c ih

/-- The nodes on the way: each comes from the one before by a payload, then any calls. -/
private theorem reach_way {N : Nat → Node} (first : Reachable start (N 0))
    (step : ∀ i < n, Reachable ((N i).newPayloadStep (V i) (P i)).2 (N (i + 1))) :
    ∀ i ≤ n, Reachable start (N i) := by
  intro i
  induction i with
  | zero => exact fun _ => first
  | succ i ih =>
    intro hi
    exact reach_trans (.newPayload (V i) (P i) (ih (by omega))) (step i hi)

private theorem unknown_way {root : Hash32} {N : Nat → Node}
    (step : ∀ i < n, Reachable ((N i).newPayloadStep (V i) (P i)).2 (N (i + 1)))
    (last : (N n).blocks[root]? = none) : ∀ k ≤ n, (N (n - k)).blocks[root]? = none := by
  intro k
  induction k with
  | zero => exact fun _ => last
  | succ k ih =>
    intro hk
    have h := step (n - (k + 1)) (by omega)
    rw [show n - (k + 1) + 1 = n - k by omega] at h
    exact (Reachable.newPayload (V _) (P _) .refl).keeps.lookup_eq_none
      (h.keeps.lookup_eq_none (ih (by omega)))

private theorem known_way {N : Nat → Node} (f : Feed config transition anchor start n V P C H chain)
    (first : Reachable start (N 0))
    (step : ∀ i < n, Reachable ((N i).newPayloadStep (V i) (P i)).2 (N (i + 1)))
    (last : (N n).blocks[anchor.header.parentHash]? = none)
    (good : ∀ i ≤ n, ¬ Bad n C H (N i)) :
    ∀ i ≤ n, Way config transition anchor.header.parentHash start (N i) ∧
      ∀ j ≤ i, (N i).blocks[H j]? ≠ none := by
  have way : ∀ i ≤ n, Way config transition anchor.header.parentHash start (N i) := by
    intro i hi
    refine way_of_reachable f (reach_way first step i hi) ?_
    have := unknown_way step last (n - i) (by omega)
    rwa [show n - (n - i) = i by omega] at this
  intro i
  induction i with
  | zero =>
    refine fun hi => ⟨way 0 hi, fun j hj => ?_⟩
    obtain rfl : j = 0 := by omega
    obtain ⟨b, -, hb, -⟩ := anchor_kept f (way 0 hi)
    rw [hb]
    simp
  | succ i ih =>
    refine fun hi => ⟨way _ hi, fun j hj => ?_⟩
    obtain ⟨w, known⟩ := ih (by omega)
    by_cases e : j = i + 1
    · subst e
      exact fun h => records f w (good i (by omega)) hi known ((step i hi).keeps.lookup_eq_none h)
    · exact fun h => known j (by omega)
        ((Reachable.newPayload (V i) (P i) .refl).keeps.lookup_eq_none
          ((step i hi).keeps.lookup_eq_none h))

/-- No payload of the chain is answered invalid. -/
private theorem never_invalid {N : Nat → Node}
    -- The feed describes a valid chain from the anchor.
    (f : Feed config transition anchor start n V P C H chain)
    -- The node reaches its pre-feed state from the anchor.
    (first : Reachable start (N 0))
    -- Arbitrary Engine calls may run between payloads.
    (step : ∀ i < n, Reachable ((N i).newPayloadStep (V i) (P i)).2 (N (i + 1)))
    -- The final node does not know the anchor parent hash.
    (last : (N n).blocks[anchor.header.parentHash]? = none)
    -- No node along the feed encountered a hash collision.
    (good : ∀ i ≤ n, ¬ Bad n C H (N i)) {i : Nat} (hi : i < n) {answer : NewPayloadAnswer}
    -- The step for block `i` produces a payload answer.
    (ha : ((N i).newPayloadStep (V i) (P i)).1 = .ok answer) :
    -- The answer is neither invalid nor invalid block hash.
    answer.payloadStatus.status ≠ .invalid ∧ answer.payloadStatus.status ≠ .invalidBlockHash := by
  have all := known_way f first step last good
  obtain ⟨w, known⟩ := all i (by omega)
  obtain ⟨w', known'⟩ := all (i + 1) hi
  have check : checkNewPayload (N i).config (V i) (P i) = .ok (.ok (C i)) := by
    rw [w.config_eq]; exact f.check i hi
  rcases hs : (N i).newPayloadStep (V i) (P i) with ⟨reply, next⟩
  rw [hs] at ha
  simp only at ha
  subst ha
  obtain ⟨st, re⟩ := answer
  refine ⟨fun bad => ?_, fun bad => ?_⟩
  · obtain ⟨c, hc, hv⟩ := known_invalid check (f.hash i hi) hs bad
    have k := step i hi
    rw [hs] at k
    have hc' := k.lookup hc (by simp [hv, Validity.isAccepted])
    have := (judged f w' (good _ hi) hi known' hc' (by simp [hv, Validity.isAccepted])).1
    rw [hv] at this
    cases this
  · obtain ⟨r, -⟩ := pair_of f w' (good _ hi) hi known'
    obtain ⟨b, hb, -, -, hv, -⟩ := r.known (i + 1) (Nat.le_refl _)
    have e := newPayloadStep_invalidBlockHash hs bad (alone start C H chain (i + 1))
      (r.config_eq.trans w.config_eq.symm)
    rw [newPayloadStep_of_known_valid (by rw [r.config_eq]; exact f.check i hi) (f.hash i hi) hb
      hv] at e
    simp only [Except.ok.injEq, NewPayloadAnswer.mk.injEq] at e
    rw [← e.1] at bad
    cases bad

/-- What the node knows of the chain once an update has validated its head. -/
private theorem validated {node : Node}
    -- The feed describes a valid chain from the anchor.
    (f : Feed config transition anchor start n V P C H chain)
    -- The node is reachable from the anchor without knowing its parent.
    (w : Way config transition anchor.header.parentHash start node) (good : ¬ Bad n C H node)
    -- Every block of the chain is known to the node.
    (known : ∀ j ≤ n, node.blocks[H j]? ≠ none) {after : Node}
    -- `after` is the result of validating from the tip.
    (ha : after = node.validateChain node.blocks.size (H n)) :
    -- The payload tree ancestors of the tip match the chain hashes.
    (∀ m, ancestors after.payloadTree m (H n) = ((List.range (n + 1)).reverse.take m).map H) ∧
      -- The payload tree contains all blocks of the chain.
      n + 1 ≤ after.payloadTree.size ∧
      -- Every block of the chain is recorded as valid with its chain post-state.
      ∀ j ≤ n, ∃ b, after.blocks[H j]? = some b ∧ b.powTotalDifficulty = none ∧
        b.validity = .valid (chain j).state := by
  obtain ⟨r, p⟩ := pair_of f w good (Nat.le_refl _) known
  obtain ⟨b, hb, -, -, hv, -⟩ := r.known n (Nat.le_refl _)
  obtain ⟨l, grown⟩ := r.sound.valid _ b _ hb hv
  have size : l.length ≤ node.blocks.size := ByHash.length_le_size grown.nodup fun x hx =>
    Std.TreeMap.mem_iff_isSome_getElem?.mpr
      (Option.isSome_iff_ne_none.mpr (p.knows grown (known n (Nat.le_refl _)) x hx))
  have landed := Pair.converge grown _ node p size (known n (Nat.le_refl _))
  have p' := p.validateChain node.blocks.size (H n)
  rw [← ha] at landed p'
  rw [hb] at landed
  obtain ⟨_, _, _, _, _, walk⟩ := p'.agree grown b landed (by simp [hv, Validity.isAccepted])
  have shape := r.walk f (Nat.le_refl _) rfl p.unknownOne n (Nat.le_refl _)
  have entries : ∀ j ≤ n, ∃ b, after.blocks[H j]? = some b ∧ b.powTotalDifficulty = none ∧
      b.validity = .valid (chain j).state := by
    intro j hj
    obtain ⟨c, hc, -, hp, hcv, -⟩ := r.known j hj
    refine ⟨c, ?_, hp, hcv⟩
    rw [(walk (n + 1)).2 (H j) ?_, hc]
    rw [shape, List.take_of_length_le (by simp)]
    exact List.mem_map_of_mem (by simp; omega)
  refine ⟨fun m => (walk m).1.trans (shape m), ?_, entries⟩
  have distinct := distinct_of_known f w good (Nat.le_refl _) known
  have nodup : ((List.range (n + 1)).map H).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    refine List.Pairwise.imp_of_mem (fun {a b} ha hb hab => ?_) List.pairwise_lt_range
    exact distinct a b hab (by simp at hb; omega)
  have := ByHash.length_le_size (m := after.payloadTree) nodup fun x hx => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, hb, -⟩ := entries j (by simp at hj; omega)
    refine Std.TreeMap.mem_iff_isSome_getElem?.mpr ?_
    rw [payloadTree_lookup, hb]
    rfl
  simpa using this

/-- An update to the head of the chain is answered valid, and gives the states of the chain. -/
private theorem arrives {node : Node}
    -- The feed describes a valid chain from the anchor.
    (f : Feed config transition anchor start n V P C H chain)
    -- The node is reachable without collisions.
    (w : Way config transition anchor.header.parentHash start node) (good : ¬ Bad n C H node)
    -- Every block of the chain is known to the node.
    (known : ∀ j ≤ n, node.blocks[H j]? ≠ none) {version : Nat} {params : Lean.Json}
    {state : ForkchoiceState} {a b : Nat}
    -- The update decodes without payload attributes.
    (named : forkchoiceUpdatedParams version params = .ok (state, none))
    -- The update names the tip as head and chain blocks as safe and finalized.
    (head : state.headBlockHash = H n) (ha : a ≤ n) (hb : b ≤ n)
    -- The safe and finalized hashes point to blocks on the chain.
    (safe : state.safeBlockHash = H a) (final : state.finalizedBlockHash = H b)
    -- Both safe and finalized hashes are nonzero.
    (safeSet : state.safeBlockHash ≠ ZERO_HASH) (finalSet : state.finalizedBlockHash ≠ ZERO_HASH) :
    -- The forkchoice update returns valid at the tip.
    (node.forkchoiceUpdatedStep version params).1 =
        .ok { payloadStatus := { status := .valid, latestValidHash := some (H n) }
              payloadId := none } ∧
      -- Every block along the chain has its valid post-state recorded.
      (∀ i ≤ n, (node.forkchoiceUpdatedStep version params).2.validPostState (H i) =
        some (chain i).state) ∧
      -- The head updates to `state` unless a later block was already finalized.
      ((node.forkchoiceUpdatedStep version params).2.forkchoice = state ∨
        ∃ known, node.finalized = some known ∧ known ≠ H n ∧
          onChainOf (node.forkchoiceUpdatedStep version params).2.payloadTree known (H n) =
            true) := by
  have hW : node.validateHead version params = node.validateChain node.blocks.size (H n) := by
    simp only [Node.validateHead, named, head]
  obtain ⟨walk, size, entries⟩ := validated f w good known hW
  have blocks := (update_shape node version params).1
  have finalized : (node.validateHead version params).finalized = node.finalized :=
    (congrArg Node.finalized (validateHead_with_blocks node version params) :)
  have tree : (node.forkchoiceUpdatedStep version params).2.payloadTree =
      (node.validateHead version params).payloadTree := by simp only [payloadTree, blocks]
  rw [tree]
  generalize hw : node.validateHead version params = W at *
  obtain ⟨e, he, hp, hv⟩ := entries n (Nat.le_refl _)
  have look : W.payloadTree[H n]? = some e.toKnownPayload := by
    rw [payloadTree_lookup, he]; rfl
  have whole : chainOf W.payloadTree (H n) = (List.range (n + 1)).reverse.map H := by
    rw [chainOf, walk, List.take_of_length_le (by simpa using size)]
  have valid : e.toKnownPayload.valid = true := by
    simp [KnownBlock.toKnownPayload, hv, Validity.isValid]
  have term : chainPassesTerminalCheck W.transition W.payloadTree (H n) = true := by
    have : latestPow W.payloadTree (H n) = none := by
      rw [latestPow_eq, whole, List.findSome?_eq_none_iff]
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      obtain ⟨c, hc, hcp, -⟩ := entries j (by simp at hj; omega)
      rw [payloadTree_lookup, hc]
      exact hcp
    simp only [chainPassesTerminalCheck, this]
  have on (j : Nat) (hj : j ≤ n) : zeroOrOnChainOf W.payloadTree (H n) (H j) = true := by
    simp only [zeroOrOnChainOf, onChainOf_eq, whole, Bool.or_eq_true, List.contains_iff_mem]
    exact .inr (List.mem_map_of_mem (by simp; omega))
  have zero : zeroAfterTransition W.payloadTree W.finalized state = false := by
    simp [zeroAfterTransition, safeSet, finalSet]
  have settled : W.headAccepted version params = false := by
    simp [headAccepted, named, head, he, hv, Validity.isAccepted]
  have states : ∀ i ≤ n, (node.forkchoiceUpdatedStep version params).2.validPostState (H i) =
      some (chain i).state := by
    intro i hi
    obtain ⟨c, hc, -, hcv⟩ := entries i hi
    exact validPostState_eq_some_iff.mpr ⟨c, by rw [blocks]; exact hc, hcv⟩
  have answer := forkchoiceUpdatedStep_answer node version params (by rw [hw]; exact settled)
  rw [hw] at answer
  rw [answer]
  by_cases below : belowFinalized W.payloadTree W.finalized (H n) = true
  · have := forkchoiceUpdated_of_belowFinalized (transition := W.transition) (state := state)
      (by rw [head]; exact look) valid (by rw [head]; exact term) (by rw [head]; exact below)
    refine ⟨?_, states, .inr ?_⟩
    · simp [forkchoiceUpdatedCall, named, this, forkchoiceUpdatedResponse, head, bind,
        Except.bind, pure, Except.pure, Functor.map, Except.map]
    · rw [finalized] at below
      cases hf : node.finalized with
      | none => simp [belowFinalized, hf] at below
      | some x =>
        simp only [belowFinalized, hf, Bool.and_eq_true, bne_iff_ne] at below
        exact ⟨x, rfl, below.1.symm, below.2⟩
  · have := forkchoiceUpdated_of_zeroOrOnChainOf (transition := W.transition) (state := state)
      (by rw [head]; exact look) valid (by rw [head]; exact term)
      (by rw [head]; simpa using below) zero (by rw [head, safe]; exact on a ha)
      (by rw [head, final]; exact on b hb)
    refine ⟨?_, states, .inl ?_⟩
    · simp [forkchoiceUpdatedCall, named, this, forkchoiceUpdatedResponse, head, bind,
        Except.bind, pure, Except.pure, Functor.map, Except.map]
    · rw [forkchoiceUpdatedStep_of_applied (by rw [hw]; exact settled) named
        (by rw [hw]; exact this)]
      rfl

end Chain

section Answer

/-- An execution node never gets stuck on a valid chain, whatever it saw before.

It gets the payloads of a valid chain in order, with any other calls in between.

It answers none of them invalid, and one update then brings it to the head with the right states.

Otherwise it met another block under the hash of a block of the chain: a Keccak-256 collision. -/
theorem Node.validChain_recovery {config : ChainConfig} {transition : TransitionConfiguration}
    {anchor : RecentBlock} {total n : Nat} {start : Node}
    -- The requests, the blocks that they carry, the hashes and the chain before each block.
    {version : Nat → Nat} {params : Nat → Lean.Json}
    {checked : (i : Nat) → CheckedBlock (version i)} {hash : Nat → Hash32}
    {chain : Nat → BlockChain} {node : Nat → Node}
    {version' a b : Nat} {params' : Lean.Json} {state : ForkchoiceState}
    -- The node starts from the anchor block and its post-state.
    (starts : Node.ofAnchor config transition anchor (chain 0).state total = some start)
    -- The anchor block is at or after the Paris merge fork.
    (paris : .paris ≤ anchor.fork)
    -- The anchor header hashes to the initial hash of the chain.
    (anchorHash : anchor.header.hash = .ok (hash 0))
    -- The reference chain starts at the anchor block.
    (base : chain 0 = { config, state := (chain 0).state, recent := [anchor] })
    -- Each payload request passes the payload checks.
    (check : ∀ i < n, checkNewPayload config (version i) (params i) = .ok (.ok (checked i)))
    -- Each checked block header hashes to the next hash in the chain.
    (blockHash : ∀ i < n, (checked i).block.header.hash = .ok (hash (i + 1)))
    -- Each checked block passes the state transition on the chain before it.
    (run : ∀ i < n, stateTransition (chain i) (checked i).block false = .ok (chain (i + 1)).state)
    -- Each step appends the checked block and its post-state to the chain.
    (next : ∀ i < n, chain (i + 1) = (chain i).addBlock (checked i).block (chain (i + 1)).state)
    -- The node reaches its starting state before the chain feed after any history.
    (history : Reachable start (node 0))
    -- Between consecutive payloads of the chain, any sequence of Engine calls may occur.
    (step : ∀ i < n, Reachable ((node i).newPayloadStep (version i) (params i)).2 (node (i + 1)))
    -- The node knows no block under the parent hash of the anchor.
    (unknown : (node n).blocks[anchor.header.parentHash]? = none)
    -- The final update decodes to a forkchoice state with no payload attributes.
    (named : forkchoiceUpdatedParams version' params' = .ok (state, none))
    -- The update names the tip of the chain as head.
    (head : state.headBlockHash = hash n)
    -- The safe block index lies on the chain.
    (ha : a ≤ n)
    -- The finalized block index lies on the chain.
    (hb : b ≤ n)
    -- The update names block `a` as safe.
    (safe : state.safeBlockHash = hash a)
    -- The update names block `b` as finalized.
    (final : state.finalizedBlockHash = hash b)
    -- The safe block hash is nonzero.
    (safeSet : state.safeBlockHash ≠ ZERO_HASH)
    -- The finalized block hash is nonzero.
    (finalSet : state.finalizedBlockHash ≠ ZERO_HASH) :
    -- No payload of the chain is answered invalid.
    ((∀ i < n, ∀ answer, ((node i).newPayloadStep (version i) (params i)).1 = .ok answer →
        answer.payloadStatus.status ≠ .invalid ∧
          answer.payloadStatus.status ≠ .invalidBlockHash) ∧
      -- The update is answered valid.
      ((node n).forkchoiceUpdatedStep version' params').1 =
        .ok { payloadStatus := { status := .valid, latestValidHash := some (hash n) }
              payloadId := none } ∧
      -- The node then knows each block of the chain as valid, with the state of the chain after it.
      (∀ i ≤ n, ((node n).forkchoiceUpdatedStep version' params').2.validPostState (hash i) =
        some (chain i).state) ∧
      -- The last block is its head, unless it had already finalized a block after it.
      (((node n).forkchoiceUpdatedStep version' params').2.forkchoice = state ∨
        ∃ known, (node n).finalized = some known ∧ known ≠ hash n ∧
          onChainOf ((node n).forkchoiceUpdatedStep version' params').2.payloadTree known
            (hash n) = true)) ∨
    -- Or the node met another block under the hash of a block of the chain, and the two collide:
    ∃ i < n, ∃ j ≤ n, ∃ c, (node j).blocks[hash (i + 1)]? = some c ∧
      -- the encodings of the two headers,
      ((∃ x y, Codec.encode (checked i).block.header = .ok x ∧
          Codec.encode c.full.2.header = .ok y ∧ IsCollision keccak256 (x, y)) ∨
        -- or a pair that the search over the tries of the two transaction lists returns,
        (∃ xs ys pair, (checked i).block.transactions.mapM encodeTransaction = .ok xs ∧
          c.full.2.transactions.mapM encodeTransaction = .ok ys ∧
          findIndexedCollision keccak256 xs ys = some pair ∧ IsCollision keccak256 pair) ∨
        -- or a pair that the search over the tries of the two withdrawal lists returns.
        ∃ (h : .shapella ≤ (checked i).fork) (h' : .shapella ≤ c.full.1) (xs ys : List ByteArray)
          (pair : ByteArray × ByteArray),
          ((checked i).block.withdrawals h).mapM Codec.encode = .ok xs ∧
          (c.full.2.withdrawals h').mapM Codec.encode = .ok ys ∧
          findIndexedCollision keccak256 xs ys = some pair ∧ IsCollision keccak256 pair) := by
  have f : Feed config transition anchor start n version params checked hash chain :=
    ⟨paris, ⟨total, starts⟩, anchorHash, base, check, blockHash, run, next⟩
  by_cases bad : ∃ j ≤ n, Bad n checked hash (node j)
  · obtain ⟨j, hj, i, hi, c, hc, clash⟩ := bad
    exact .inr ⟨i, hi, j, hj, c, hc, clash⟩
  · have good : ∀ i ≤ n, ¬ Bad n checked hash (node i) := fun i hi h => bad ⟨i, hi, h⟩
    obtain ⟨w, known⟩ := known_way f history step unknown good n (Nat.le_refl _)
    exact .inl ⟨fun i hi answer h => never_invalid f history step unknown good hi h,
      arrives f w (good n (Nat.le_refl _)) known named head ha hb safe final safeSet finalSet⟩

end Answer

end ChainRecovery

end EthLib.Engine
