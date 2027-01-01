module

public import EthLib.Engine.Proofs.Node.Agreement
import all EthLib.Engine.Proofs.Node.Agreement
import EthLib.Execution.Proofs.Blocks.Header

/-!
# Proofs: execution node recovery on a valid chain

After any calls, an execution node answers each payload of a valid chain valid or accepted.

One forkchoice update naming the tip is then valid, with every post-state along the chain.

Otherwise the node met a Keccak-256 collision on a header, transaction trie or withdrawal trie.

It assumes that the node knows no block under the parent hash of the anchor.
-/

@[expose] public section

namespace EthLib.Engine.Node

open EthLib EthLib.Base EthLib.Engine
open EthLib.Execution.Blocks
open EthLib.Execution.Transactions (Transaction)

section Chain

/-- A valid chain of `n` payloads from the anchor, with the requests that carry them. -/
private structure ChainFeed (config : ChainConfig) (transition : TransitionConfiguration)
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
private def chainEntry (C : (i : Nat) → CheckedBlock (V i)) (chain : Nat → BlockChain)
    (i : Nat) : KnownBlock :=
  { full := ⟨(C i).fork, (C i).block⟩, powTotalDifficulty := none
    validity := .valid (chain (i + 1)).state }

/-- The recent block at a height of the chain. -/
private def recentAt (anchor : RecentBlock) (C : (i : Nat) → CheckedBlock (V i)) : Nat → RecentBlock
  | 0 => anchor
  | i + 1 => { fork := (C i).fork, header := (C i).block.header, ommers := (C i).block.ommers }

/-- A node that knows the first blocks of the chain, and nothing else. -/
private def chainOnlyNode (start : Node) (C : (i : Nat) → CheckedBlock (V i)) (H : Nat → Hash32)
    (chain : Nat → BlockChain) : Nat → Node
  | 0 => start
  | i + 1 => (chainOnlyNode start C H chain i).recordBlock (H (i + 1)) (chainEntry C chain i)

private theorem start_holds_anchor (f : ChainFeed config transition anchor start n V P C H chain) :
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
private theorem take_reverse_window {α : Type} (k : Nat) (l : List α) (x : α) :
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

private theorem ChainFeed.recent (f : ChainFeed config transition anchor start n V P C H chain) :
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
    exact take_reverse_window 254 _ _

private theorem ChainFeed.config_eq (f : ChainFeed config transition anchor start n V P C H chain) :
    ∀ i ≤ n, chain i = { config, state := (chain i).state, recent := (chain i).recent } := by
  intro i
  induction i with
  | zero => intro _; rw [f.base]
  | succ i ih =>
    intro hi
    rw [f.next i hi]
    simp only [BlockChain.addBlock]
    rw [ih (by omega)]

private theorem ChainFeed.last (f : ChainFeed config transition anchor start n V P C H chain)
    {i : Nat}
    (hi : i ≤ n) : (chain i).recent.getLast? = some (recentAt anchor C i) := by
  rw [f.recent i hi, range_reverse, List.getLast?_reverse]
  rfl

private theorem ChainFeed.recentAt_hash
    (f : ChainFeed config transition anchor start n V P C H chain) {i : Nat}
    (hi : i ≤ n) : (recentAt anchor C i).header.hash = .ok (H i) := by
  cases i with
  | zero => exact f.first
  | succ i => exact f.hash i hi

private theorem ChainFeed.link (f : ChainFeed config transition anchor start n V P C H chain)
    {i : Nat}
    (hi : i < n) : (C i).block.header.parentHash = H i ∧
      (C i).block.header.number = (recentAt anchor C i).header.number + 1 := by
  obtain ⟨steps, _⟩ := stateTransition_steps (f.run i hi)
  obtain ⟨p, hl, hn, hh⟩ := checkBlock_link steps.checksOk
  rw [f.last (by omega)] at hl
  cases hl
  rw [f.recentAt_hash (by omega)] at hh
  exact ⟨(Except.ok.inj hh).symm, hn⟩

private theorem ChainFeed.number (f : ChainFeed config transition anchor start n V P C H chain) :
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
private theorem ChainFeed.paris_at (f : ChainFeed config transition anchor start n V P C H chain) :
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

/-- Two blocks whose headers have one hash and different numbers give a collision. -/
private theorem header_clash {hash : Hash32} {b c : KnownBlock}
    (hb : b.full.2.header.hash = .ok hash) (hc : c.full.2.header.hash = .ok hash)
    (hn : b.full.2.header.number ≠ c.full.2.header.number) : BlockCollision b c := by
  obtain ⟨x, encB, kB⟩ := Header.hash_eq_ok_iff.mp hb
  obtain ⟨y, encC, kC⟩ := Header.hash_eq_ok_iff.mp hc
  refine .inl ⟨x, y, encB, encC, fun hxy => ?_, kB.trans kC.symm⟩
  simp only at hxy
  subst hxy
  exact hn (Header.number_timestamp_parentHash_of_encode_eq encB encC).1

/-! ## The node that knows this chain and nothing else -/

/-- The hashes of the chain up to a height are distinct. -/
private def Distinct (H : Nat → Hash32) (i : Nat) : Prop := ∀ a b, a < b → b ≤ i → H a ≠ H b

private theorem Distinct.mono {i j : Nat} (h : Distinct H i) (le : j ≤ i) : Distinct H j :=
  fun a b hab hb => h a b hab (by omega)

/-- What the node of the first blocks of the chain knows. -/
private structure ChainOnlyFacts (H : Nat → Hash32) (root : Hash32) (config : ChainConfig)
    (transition : TransitionConfiguration)
    (anchor : RecentBlock) (start : Node) (C : (i : Nat) → CheckedBlock (V i))
    (chain : Nat → BlockChain) (i : Nat) (node : Node) : Prop where
  sound : Sound root start node
  consistent : node.Consistent
  config_eq : node.config = config
  transition_eq : node.transition = transition
  known : ∀ j ≤ i, ∃ b, node.blocks[H j]? = some b ∧ b.toRecentBlock = recentAt anchor C j ∧
    b.powTotalDifficulty = none ∧ b.validity = .valid (chain j).state ∧
    ∀ k, j = k + 1 → b = chainEntry C chain k
  only : ∀ (x : Hash32) c, node.blocks[x]? = some c → ∃ j ≤ i, x = H j

private theorem ChainOnlyFacts.walk {root : Hash32} {i : Nat} {node : Node}
    (f : ChainFeed config transition anchor start n V P C H chain)
    (r : ChainOnlyFacts H root config transition anchor start C chain i node) (hi : i ≤ n)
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

private theorem ChainOnlyFacts.chainAt {root : Hash32} {i : Nat} {node : Node}
    (f : ChainFeed config transition anchor start n V P C H chain)
    (r : ChainOnlyFacts H root config transition anchor start C chain i node) (hi : i ≤ n)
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
private theorem chainOnlyFacts_of_distinct
    (f : ChainFeed config transition anchor start n V P C H chain) :
    ∀ i ≤ n, Distinct H i → (∀ j ≤ i, H j ≠ anchor.header.parentHash) →
      ChainOnlyFacts H anchor.header.parentHash config transition anchor start C chain i
        (chainOnlyNode start C H chain i) := by
  intro i
  obtain ⟨hc, ht, b₀, hb₀, hr₀, hp₀, hv₀, only₀⟩ := start_holds_anchor f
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
    have none : (chainOnlyNode start C H chain i).blocks[anchor.header.parentHash]? = none := by
      cases h : (chainOnlyNode start C H chain i).blocks[anchor.header.parentHash]? with
      | none => rfl
      | some c =>
        obtain ⟨j, hj, e⟩ := r.only _ c h
        exact absurd e.symm (roots j (by omega))
    have fresh : Fresh (chainOnlyNode start C H chain i) (H (i + 1)) := by
      intro c hx
      obtain ⟨j, hj, e⟩ := r.only _ c hx
      exact absurd e.symm (distinct j (i + 1) (by omega) (by omega))
    have link := (f.link (i := i) hi).1
    obtain ⟨b, hb, hbr, hbp, hbv, -⟩ := r.known i (by omega)
    have valid : (chainOnlyNode start C H chain i).validPostState (C i).block.header.parentHash =
        some (chain i).state := by
      rw [link]
      exact validPostState_eq_some_iff.mpr ⟨b, hb, hbv⟩
    have at' := r.chainAt f (by omega) rfl none (j := i) (by omega)
    have term : ∀ q, ((chainOnlyNode start C H chain i).chainAt (C i).block.header.parentHash
        (chain i).state).recent.getLast? = some q →
        passesTerminalCheck (chainOnlyNode start C H chain i).transition
          ((chainOnlyNode start C H chain i).totalDifficulty (C i).block.header.parentHash) q =
            true := by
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
        rw [chainOnlyNode, recorded] at hx
        cases hx
        exact ⟨f.hash i hi, .inl (f.paris_at (i := i + 1) hi)⟩
      · rw [chainOnlyNode, recordBlock_lookup_of_ne _ _ hne] at hx
        exact r.consistent x c hx
    · by_cases e : j = i + 1
      · subst e
        exact ⟨chainEntry C chain i, recorded _ _ _, rfl, rfl, rfl, fun k hk => by cases hk; rfl⟩
      · obtain ⟨c, hx, rest⟩ := r.known j (by omega)
        refine ⟨c, ?_, rest⟩
        rw [chainOnlyNode, recordBlock_lookup_of_ne _ _ (distinct j (i + 1) (by omega) (by omega))]
        exact hx
    · by_cases hne : x = H (i + 1)
      · exact ⟨i + 1, Nat.le_refl _, hne⟩
      · rw [chainOnlyNode, recordBlock_lookup_of_ne _ _ hne] at hx
        obtain ⟨j, hj, e⟩ := r.only x c hx
        exact ⟨j, by omega, e⟩

/-- A node knows, under the hash of a payload of the chain, a block that collides with it. -/
private def HoldsCollidingBlock (n : Nat) (C : (i : Nat) → CheckedBlock (V i)) (H : Nat → Hash32)
    (chain : Nat → BlockChain) (node : Node) : Prop :=
  ∃ i < n, ∃ c, node.blocks[H (i + 1)]? = some c ∧ BlockCollision (chainEntry C chain i) c

/-- What every node on the way satisfies, whatever calls it got. -/
private structure ReachedFacts (config : ChainConfig) (transition : TransitionConfiguration)
    (root : Hash32) (start node : Node) : Prop where
  sound : Sound root start node
  consistent : node.Consistent
  config_eq : node.config = config
  transition_eq : node.transition = transition
  unknown : node.blocks[root]? = none

private theorem reachedFacts_of_reachable {node : Node}
    (f : ChainFeed config transition anchor start n V P C H chain) (r : Reachable start node)
    (unknown : node.blocks[anchor.header.parentHash]? = none) :
    ReachedFacts config transition anchor.header.parentHash start node := by
  obtain ⟨hc, ht, -⟩ := start_holds_anchor f
  obtain ⟨total, starts⟩ := f.starts
  exact ⟨(sound_of_ofAnchor starts).reach r, r.consistent (consistent_of_ofAnchor starts),
    r.config.trans hc, r.transition.trans ht, unknown⟩

/-- Under a hash of the chain, a node without a collision knows the block of the chain. -/
private theorem full_eq_chainBlock {node : Node}
    (f : ChainFeed config transition anchor start n V P C H chain)
    (w : ReachedFacts config transition anchor.header.parentHash start node)
    (good : ¬ HoldsCollidingBlock n C H chain node)
    {i : Nat} (hi : i < n) (ne : H (i + 1) ≠ H 0) {c : KnownBlock}
    (hc : node.blocks[H (i + 1)]? = some c) : c.full = ⟨(C i).fork, (C i).block⟩ := by
  obtain ⟨-, -, b₀, hb₀, -, -, -, only₀⟩ := start_holds_anchor f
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
private theorem anchor_kept {node : Node}
    (f : ChainFeed config transition anchor start n V P C H chain)
    (w : ReachedFacts config transition anchor.header.parentHash start node) :
    ∃ b, start.blocks[H 0]? = some b ∧ node.blocks[H 0]? = some b ∧ b.toRecentBlock = anchor := by
  obtain ⟨-, -, b₀, hb₀, hr, -, hv, -⟩ := start_holds_anchor f
  exact ⟨b₀, hb₀, w.sound.base.lookup hb₀ (by simp [hv, Validity.isAccepted]), hr⟩

/-- A hash that comes twice in the chain gives a collision in a node that knows it. -/
private theorem distinct_of_known {node : Node}
    (f : ChainFeed config transition anchor start n V P C H chain)
    (w : ReachedFacts config transition anchor.header.parentHash start node)
    (good : ¬ HoldsCollidingBlock n C H chain node)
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
        show (C a).block.header.number ≠ _
        have h₁ := f.number (a + 1) (by omega)
        have h₂ : c.full.2.header.number = anchor.header.number :=
          congrArg (·.header.number) hr
        simp only [recentAt] at h₁
        rw [h₁, h₂]
        omega
      · rw [full_eq_chainBlock f w good (by omega) z hc']
        rfl
  refine good ⟨b, by omega, c, hc, header_clash (f.hash b (by omega)) hash ?_⟩
  show (C b).block.header.number ≠ _
  have h₁ := f.number (b + 1) (by omega)
  have h₂ := f.number a (by omega)
  simp only [recentAt] at h₁
  rw [h₁, number, h₂]
  omega

/-- The node of the chain alone and a node on the way, side by side. -/
private theorem chainOnlyPair {node : Node}
    -- The requests carry a valid chain from the anchor.
    (f : ChainFeed config transition anchor start n V P C H chain)
    -- The node is reached from the start without knowing the parent of the anchor.
    (w : ReachedFacts config transition anchor.header.parentHash start node)
    -- The node holds no block that collides with a block of the chain under its hash.
    (good : ¬ HoldsCollidingBlock n C H chain node)
    -- The node knows the first blocks of the chain.
    {i : Nat} (hi : i ≤ n) (known : ∀ j ≤ i, node.blocks[H j]? ≠ none) :
    -- The node of these blocks alone has its facts, and pairs with the node.
    ChainOnlyFacts H anchor.header.parentHash config transition anchor start C chain i
        (chainOnlyNode start C H chain i) ∧
      Pair anchor.header.parentHash start (chainOnlyNode start C H chain i) node := by
  have distinct := distinct_of_known f w good hi known
  have roots : ∀ j ≤ i, H j ≠ anchor.header.parentHash := fun j hj e =>
    known j hj (by rw [e]; exact w.unknown)
  have r := chainOnlyFacts_of_distinct f i hi distinct roots
  obtain ⟨total, starts⟩ := f.starts
  refine ⟨r, (sound_of_ofAnchor starts).parents, r.sound, w.sound, r.consistent,
    w.config_eq.trans r.config_eq.symm, w.transition_eq.trans r.transition_eq.symm, ?_, w.unknown,
    fun x b c hb hc => ?_⟩
  · cases h : (chainOnlyNode start C H chain i).blocks[anchor.header.parentHash]? with
    | none => rfl
    | some c =>
      obtain ⟨j, hj, e⟩ := r.only _ c h
      exact absurd e.symm (roots j hj)
  · obtain ⟨j, hj, rfl⟩ := r.only x b hb
    cases j with
    | zero =>
      obtain ⟨b₀, hs, hb₀, -⟩ := anchor_kept f w
      obtain ⟨-, -, b₁, hs₁, -, -, hv, -⟩ := start_holds_anchor f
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
      rw [he j rfl, full_eq_chainBlock f w good (by omega)
        (distinct 0 (j + 1) (by omega) hj).symm hc]
      rfl

/-- A block of the chain that the node has judged is valid there, with the state of the chain. -/
private theorem valid_of_judged {node : Node}
    (f : ChainFeed config transition anchor start n V P C H chain)
    (w : ReachedFacts config transition anchor.header.parentHash start node)
    (good : ¬ HoldsCollidingBlock n C H chain node)
    {i : Nat} (hi : i ≤ n) (known : ∀ j ≤ i, node.blocks[H j]? ≠ none) {c : KnownBlock}
    (hc : node.blocks[H i]? = some c) (settled : c.validity.isAccepted = false) :
    c.validity = .valid (chain i).state ∧ node.chainAt (H i) (chain i).state = chain i := by
  obtain ⟨r, p⟩ := chainOnlyPair f w good hi known
  obtain ⟨b, hb, -, -, hv, -⟩ := r.known i (Nat.le_refl _)
  obtain ⟨l, grown⟩ := r.sound.valid _ b _ hb hv
  have same := p.agree grown c hc settled
  obtain ⟨d, _, h₁, h₂, _, _⟩ := id same
  rw [hb] at h₁
  rw [hc] at h₂
  cases h₁
  cases h₂
  exact ⟨hv, (same.chainAt p.config _).trans (r.chainAt f hi rfl p.unknownOne (Nat.le_refl _))⟩

/-- The payload after a known part of the chain is answered valid or accepted, and recorded. -/
private theorem newPayloadStep_answered_recorded {node : Node}
    -- The requests carry a valid chain from the anchor.
    (f : ChainFeed config transition anchor start n V P C H chain)
    -- The node is reached from the start without knowing the parent of the anchor.
    (w : ReachedFacts config transition anchor.header.parentHash start node)
    -- The node holds no block that collides with a block of the chain under its hash.
    (good : ¬ HoldsCollidingBlock n C H chain node)
    -- The node knows the blocks of the chain up to the parent of the payload.
    {i : Nat} (hi : i < n) (known : ∀ j ≤ i, node.blocks[H j]? ≠ none) :
    -- The payload is answered valid or accepted,
    (∃ answer, (node.newPayloadStep (V i) (P i)).1 = .ok answer ∧
      (answer.payloadStatus.status = .valid ∨ answer.payloadStatus.status = .accepted)) ∧
    -- and the next node knows it.
    (node.newPayloadStep (V i) (P i)).2.blocks[H (i + 1)]? ≠ none := by
  have check : checkNewPayload node.config (V i) (P i) = .ok (.ok (C i)) := by
    rw [w.config_eq]; exact f.check i hi
  have link := (f.link hi).1
  obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp (known i (Nat.le_refl _))
  have hp : node.blocks[(C i).block.header.parentHash]? = some q := by rw [link]; exact hq
  have put (b : KnownBlock) : (node.recordBlock (H (i + 1)) b).blocks[H (i + 1)]? ≠ none := by
    rw [recorded]; simp
  have onParent (fresh : Fresh node (H (i + 1))) :
      (∃ answer, (node.newPayloadStep (V i) (P i)).1 = .ok answer ∧
        (answer.payloadStatus.status = .valid ∨ answer.payloadStatus.status = .accepted)) ∧
      (node.newPayloadStep (V i) (P i)).2.blocks[H (i + 1)]? ≠ none := by
    rw [newPayloadStep_of_fresh check (f.hash i hi) fresh]
    obtain ⟨blk, pow, v⟩ := q
    cases v with
    | accepted v' p' =>
      simp only [Node.newPayloadOnParent, hp]
      exact ⟨⟨_, rfl, .inr rfl⟩, put _⟩
    | invalid => cases (valid_of_judged f w good (Nat.le_of_lt hi) known hq rfl).1
    | valid post =>
      by_cases hh : (C i).block.header.parentHash = node.forkchoice.headBlockHash
      · simp only [Node.newPayloadOnParent, hp, ite_eq_left hh]
        obtain ⟨hv, hchain⟩ := valid_of_judged f w good (Nat.le_of_lt hi) known hq rfl
        cases hv
        rw [executeOn_valid (block := ⟨(C i).fork, (C i).block⟩) (after := (chain (i + 1)).state)
          ⟨C i, check, rfl⟩ hp (w.consistent _ _ hp).1 ?_ ?_]
        · exact ⟨⟨_, rfl, .inl rfl⟩, put _⟩
        · intro q hl
          change (node.chainAt (C i).block.header.parentHash _).recent.getLast? = _ at hl
          rw [link, hchain, f.last (Nat.le_of_lt hi)] at hl
          cases hl
          have : .paris ≤ (recentAt anchor C i).fork := f.paris_at (Nat.le_of_lt hi)
          simp [passesTerminalCheck, this]
        · change stateTransition (node.chainAt (C i).block.header.parentHash _) _ _ = _
          rw [link, hchain]
          exact f.run i hi
      · simp only [Node.newPayloadOnParent, hp, ite_eq_right hh]
        exact ⟨⟨_, rfl, .inr rfl⟩, put _⟩
  cases hk : node.blocks[H (i + 1)]? with
  | none => exact onParent fun c hc => by rw [hk] at hc; cases hc
  | some b =>
    have known' : ∀ j ≤ i + 1, node.blocks[H j]? ≠ none := fun j hj => by
      by_cases e : j = i + 1
      · subst e; rw [hk]; simp
      · exact known j (by omega)
    obtain ⟨blk, pow, v⟩ := b
    cases v with
    | accepted v' p' => exact onParent (fresh_of hk rfl)
    | valid post =>
      simp only [Node.newPayloadStep, check, f.hash i hi, hk]
      exact ⟨⟨_, rfl, .inl rfl⟩, by simp⟩
    | invalid => cases (valid_of_judged f w good hi known' hk rfl).1

/-- The nodes on the way: each comes from the one before by a payload, then any calls. -/
private theorem reachable_way {N : Nat → Node} (first : Reachable start (N 0))
    (step : ∀ i < n, Reachable ((N i).newPayloadStep (V i) (P i)).2 (N (i + 1))) :
    ∀ i ≤ n, Reachable start (N i) := by
  intro i
  induction i with
  | zero => exact fun _ => first
  | succ i ih =>
    intro hi
    exact (Reachable.newPayload (V i) (P i) (ih (by omega))).trans (step i hi)

private theorem lookup_root_eq_none_way {root : Hash32} {N : Nat → Node}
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

/-- Each node on the way has its facts and knows the blocks of the chain fed so far. -/
private theorem reachedFacts_knows_chain {N : Nat → Node}
    -- The requests carry a valid chain from the anchor.
    (f : ChainFeed config transition anchor start n V P C H chain)
    -- Any calls reach the first node from the start.
    (first : Reachable start (N 0))
    -- Each payload, then any calls, reach the next node.
    (step : ∀ i < n, Reachable ((N i).newPayloadStep (V i) (P i)).2 (N (i + 1)))
    -- The last node knows no block under the parent hash of the anchor.
    (last : (N n).blocks[anchor.header.parentHash]? = none)
    -- No node holds a block that collides with a block of the chain under its hash.
    (good : ∀ i ≤ n, ¬ HoldsCollidingBlock n C H chain (N i)) :
    -- Each node has its facts and knows the first blocks of the chain.
    ∀ i ≤ n, ReachedFacts config transition anchor.header.parentHash start (N i) ∧
      ∀ j ≤ i, (N i).blocks[H j]? ≠ none := by
  have way : ∀ i ≤ n, ReachedFacts config transition anchor.header.parentHash start (N i) := by
    intro i hi
    refine reachedFacts_of_reachable f (reachable_way first step i hi) ?_
    have := lookup_root_eq_none_way step last (n - i) (by omega)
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
      exact fun h => (newPayloadStep_answered_recorded f w (good i (by omega)) hi known).2
        ((step i hi).keeps.lookup_eq_none h)
    · exact fun h => known j (by omega)
        ((Reachable.newPayload (V i) (P i) .refl).keeps.lookup_eq_none
          ((step i hi).keeps.lookup_eq_none h))

/-- What the node knows of the chain once an update has validated its head. -/
private theorem validateChain_settles {node : Node}
    -- The feed describes a valid chain from the anchor.
    (f : ChainFeed config transition anchor start n V P C H chain)
    -- The node is reached from the start without knowing the parent of the anchor.
    (w : ReachedFacts config transition anchor.header.parentHash start node)
    -- The node holds no block that collides with a block of the chain under its hash.
    (good : ¬ HoldsCollidingBlock n C H chain node)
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
  obtain ⟨r, p⟩ := chainOnlyPair f w good (Nat.le_refl _) known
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
private theorem forkchoiceUpdatedStep_settles {node : Node}
    -- The feed describes a valid chain from the anchor.
    (f : ChainFeed config transition anchor start n V P C H chain)
    -- The node is reached from the start without knowing the parent of the anchor.
    (w : ReachedFacts config transition anchor.header.parentHash start node)
    -- The node holds no block that collides with a block of the chain under its hash.
    (good : ¬ HoldsCollidingBlock n C H chain node)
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
      -- The node adopts `state`, unless it already knew a finalized block after the tip.
      ((node.forkchoiceUpdatedStep version params).2.forkchoice = state ∨
        ∃ known, node.finalized = some known ∧ known ≠ H n ∧
          onChainOf (node.forkchoiceUpdatedStep version params).2.payloadTree known (H n) =
            true) := by
  have hW : node.validateHead version params = node.validateChain node.blocks.size (H n) := by
    simp only [Node.validateHead, named, head]
  obtain ⟨walk, size, entries⟩ := validateChain_settles f w good known hW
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

/-- A node fed the payloads of a valid chain answers each valid or accepted, whatever came before.

One update that names the tip is then valid, with the state after each block of the chain.

Otherwise a node on the way holds a block that collides with a block of the chain under its hash.
-/
theorem validChain_recovery {config : ChainConfig} {transition : TransitionConfiguration}
    {anchor : RecentBlock} {post : Execution.State.State} {total n : Nat} {start : Node}
    -- The requests, their blocks, the hashes, the chain up to each height and the nodes.
    {version : Nat → Nat} {params : Nat → Lean.Json}
    {checked : (i : Nat) → CheckedBlock (version i)} {hash : Nat → Hash32}
    {chain : Nat → BlockChain} {node : Nat → Node}
    -- The final update: its version, parameters and state, and the safe and finalized heights.
    {updateVersion safeIndex finalizedIndex : Nat} {updateParams : Lean.Json}
    {state : ForkchoiceState}
    -- The node starts from the anchor block and its post-state.
    (starts : Node.ofAnchor config transition anchor post total = some start)
    -- The anchor block is at or after the Paris merge fork.
    (paris : .paris ≤ anchor.fork)
    -- The anchor header hashes to the initial hash of the chain.
    (anchorHash : anchor.header.hash = .ok (hash 0))
    -- The reference chain starts at the anchor block.
    (base : chain 0 = { config, state := post, recent := [anchor] })
    -- Each payload request passes the payload checks.
    (check : ∀ i < n, checkNewPayload config (version i) (params i) = .ok (.ok (checked i)))
    -- Each checked block header hashes to the next hash in the chain.
    (blockHash : ∀ i < n, (checked i).block.header.hash = .ok (hash (i + 1)))
    -- Each checked block passes the state transition on the chain before it.
    (blockRuns :
      ∀ i < n, stateTransition (chain i) (checked i).block false = .ok (chain (i + 1)).state)
    -- Each step appends the checked block and its post-state to the chain.
    (chainExtends :
      ∀ i < n, chain (i + 1) = (chain i).addBlock (checked i).block (chain (i + 1)).state)
    -- Any calls take the node from the anchor to the node that gets the first payload.
    (history : Reachable start (node 0))
    -- Between consecutive payloads of the chain, any sequence of Engine calls may occur.
    (step : ∀ i < n, Reachable ((node i).newPayloadStep (version i) (params i)).2 (node (i + 1)))
    -- Assumed: the last node knows no block under the parent hash of the anchor (no hash cycle).
    (unknown : (node n).blocks[anchor.header.parentHash]? = none)
    -- The final update decodes to a forkchoice state with no payload attributes.
    (updateDecodes : forkchoiceUpdatedParams updateVersion updateParams = .ok (state, none))
    -- The update names the tip of the chain as head.
    (headIsTip : state.headBlockHash = hash n)
    -- The safe block index lies on the chain.
    (safeOnChain : safeIndex ≤ n)
    -- The finalized block index lies on the chain.
    (finalizedOnChain : finalizedIndex ≤ n)
    -- The update names the block at the safe index as safe.
    (safeOnChainBlock : state.safeBlockHash = hash safeIndex)
    -- The update names the block at the finalized index as finalized.
    (finalizedOnChainBlock : state.finalizedBlockHash = hash finalizedIndex)
    -- The safe block hash is nonzero.
    (safeSet : state.safeBlockHash ≠ ZERO_HASH)
    -- The finalized block hash is nonzero.
    (finalSet : state.finalizedBlockHash ≠ ZERO_HASH) :
    -- Each payload of the chain is answered valid or accepted.
    ((∀ i < n, ∃ answer, ((node i).newPayloadStep (version i) (params i)).1 = .ok answer ∧
        (answer.payloadStatus.status = .valid ∨ answer.payloadStatus.status = .accepted)) ∧
      -- The update is answered valid.
      ((node n).forkchoiceUpdatedStep updateVersion updateParams).1 =
        .ok { payloadStatus := { status := .valid, latestValidHash := some (hash n) }
              payloadId := none } ∧
      -- The node then knows each block of the chain as valid, with the state of the chain after it.
      (∀ i ≤ n,
        ((node n).forkchoiceUpdatedStep updateVersion updateParams).2.validPostState (hash i) =
          some (chain i).state) ∧
      -- The node adopts the update, unless it knew a finalized block after the tip (step 2 skip).
      (((node n).forkchoiceUpdatedStep updateVersion updateParams).2.forkchoice = state ∨
        ∃ known, (node n).finalized = some known ∧ known ≠ hash n ∧
          onChainOf ((node n).forkchoiceUpdatedStep updateVersion updateParams).2.payloadTree known
            (hash n) = true)) ∨
    -- Or a node on the way holds a block that collides with a block of the chain under its hash.
    ∃ i < n, ∃ j ≤ n, ∃ c, (node j).blocks[hash (i + 1)]? = some c ∧
      BlockCollision
        { full := ⟨(checked i).fork, (checked i).block⟩, powTotalDifficulty := none
          validity := .valid (chain (i + 1)).state } c := by
  have anchorState : (chain 0).state = post := by rw [base]
  have f : ChainFeed config transition anchor start n version params checked hash chain :=
    ⟨paris, ⟨total, by rw [anchorState]; exact starts⟩, anchorHash,
      by rw [anchorState]; exact base, check, blockHash, blockRuns, chainExtends⟩
  by_cases bad : ∃ j ≤ n, HoldsCollidingBlock n checked hash chain (node j)
  · obtain ⟨j, hj, i, hi, c, hc, clash⟩ := bad
    exact .inr ⟨i, hi, j, hj, c, hc, clash⟩
  · have good : ∀ i ≤ n, ¬ HoldsCollidingBlock n checked hash chain (node i) :=
      fun i hi h => bad ⟨i, hi, h⟩
    have way := reachedFacts_knows_chain f history step unknown good
    obtain ⟨w, known⟩ := way n (Nat.le_refl _)
    refine .inl ⟨fun i hi => ?_,
      forkchoiceUpdatedStep_settles f w (good n (Nat.le_refl _)) known updateDecodes headIsTip
        safeOnChain finalizedOnChain safeOnChainBlock finalizedOnChainBlock safeSet finalSet⟩
    obtain ⟨wi, knowni⟩ := way i (by omega)
    exact (newPayloadStep_answered_recorded f wi (good i (by omega)) hi knowni).1

end EthLib.Engine.Node
