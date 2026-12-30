module

public import EthLib.Engine.Proofs.Node.Grounded
import all EthLib.Engine.Proofs.Node.Grounded

/-!
# Proofs: the latest valid hash of an invalid block on an execution node

An update to a block answered `INVALID` gives the latest valid hash of that first answer.

Sources, at commit `074c220` of execution-apis:

- steps 2 to 4 of the [payload validation][validation] of Paris
- the method [`engine_forkchoiceUpdatedV1`][update] of Paris

[validation]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/engine/paris.md#payload-validation
[update]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/engine/paris.md#engine_forkchoiceupdatedv1
-/

public section

namespace EthLib.Engine

open EthLib.Base
open EthLib.Execution.Blocks (Block RecentBlock)
open EthLib.Execution.Transactions (Transaction)

namespace Node

variable {node : Node} {version : Nat} {params : Lean.Json}

/-- Each block of a path of invalid blocks is known as invalid. -/
private theorem InvalidDescent.mem_invalid {l : List Hash32} {v : Hash32}
    (h : node.InvalidDescent l v) :
    ∀ x ∈ l, ∃ c, node.blocks[x]? = some c ∧ c.validity = .invalid := by
  induction l with
  | nil => simp
  | cons y rest ih =>
    obtain ⟨b, hb, hi, -, hr⟩ := h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨b, hb, hi⟩
    · exact ih hr x hx

/-- The end of a path of invalid blocks is known as valid. -/
private theorem InvalidDescent.end_valid {l : List Hash32} {v : Hash32}
    (h : node.InvalidDescent l v) : ∃ post, node.validPostState v = some post := by
  induction l with
  | nil => exact h
  | cons y rest ih =>
    obtain ⟨b, -, -, -, hr⟩ := h
    exact ih hr

/-- The walk from the start of a path of invalid blocks runs along the path, then from its end. -/
private theorem InvalidDescent.ancestors {l : List Hash32} {v : Hash32}
    (h : node.InvalidDescent l v) :
    ∀ n, l.length ≤ n →
      Engine.ancestors node.payloadTree n (l.headD v) =
        l ++ Engine.ancestors node.payloadTree (n - l.length) v := by
  induction l with
  | nil => intro n _; simp
  | cons y rest ih =>
    obtain ⟨b, hb, -, hp, hr⟩ := h
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    have ht : node.payloadTree[y]? = some b.toKnownPayload := by
      rw [payloadTree_lookup, hb]
      rfl
    have hpar : b.toKnownPayload.parentHash = rest.headD v := hp
    simp only [List.headD_cons, Engine.ancestors, ht, hpar, List.length_cons, List.cons_append]
    rw [ih hr m (by simp at hn; omega)]
    congr 2
    simp

/-- A path of invalid blocks with no repeat, with its end, fits within the length of the tree. -/
private theorem InvalidDescent.length_le {l : List Hash32} {v : Hash32}
    (h : node.InvalidDescent l v) (hn : (l ++ [v]).Nodup) : l.length + 1 ≤
        node.payloadTree.size := by
  have := ByHash.length_le_size (m := node.payloadTree) hn fun x hx => by
    obtain ⟨c, hc, -⟩ := InvalidDescent.not_accepted h x hx
    exact Std.TreeMap.mem_iff_isSome_getElem?.mpr (by simp [payloadTree_lookup, hc])
  simpa using this

/-- A path of invalid blocks with no repeat has its end as the latest valid block of its start. -/
private theorem InvalidDescent.latestValidOnChain {l : List Hash32} {v : Hash32}
    (h : node.InvalidDescent l v) (hn : (l ++ [v]).Nodup) :
    Engine.latestValidOnChain node.payloadTree (l.headD v) = some v := by
  have hlen := h.length_le hn
  obtain ⟨m, hm⟩ : ∃ m, node.payloadTree.size - l.length = m + 1 :=
    ⟨node.payloadTree.size - l.length - 1, by omega⟩
  obtain ⟨c, hc, -⟩ := InvalidDescent.not_accepted h v (by simp)
  obtain ⟨post, hpost⟩ := h.end_valid
  obtain ⟨c', hc', hv⟩ := validPostState_eq_some_iff.mp hpost
  rw [hc] at hc'
  cases hc'
  have ht : node.payloadTree[v]? = some c.toKnownPayload := by
    rw [payloadTree_lookup, hc]
    rfl
  -- The blocks of the path are not valid, and the end is.
  have hNone : l.find? (fun x => (node.payloadTree[x]?).any (·.valid)) = none := by
    rw [List.find?_eq_none]
    intro x hx
    obtain ⟨d, hd, hi⟩ := h.mem_invalid x hx
    simp [payloadTree_lookup, hd, KnownBlock.toKnownPayload, hi, Validity.isValid]
  rw [Engine.latestValidOnChain_eq]
  unfold chainOf
  rw [h.ancestors node.payloadTree.size (by omega), hm, List.find?_append, hNone, Option.none_or,
    Engine.ancestors, ht]
  simp [ht, KnownBlock.toKnownPayload, hv, Validity.isValid]

/-- On a grounded node, the first totals on the walk from a valid block with none are terminal. -/
private theorem Grounded.findSome?_ancestors (hg : node.Grounded) :
    ∀ m (x : Hash32) c, node.blocks[x]? = some c → c.validity.isValid = true →
      c.powTotalDifficulty = none → ∀ t pt, (Engine.ancestors node.payloadTree m x).findSome?
        (fun h => (node.payloadTree[h]?).bind (·.powTotalDifficulty)) = some (t, pt) →
        isTerminalPowBlock node.transition t pt = true := by
  intro m
  induction m with
  | zero =>
    intro x c _ _ _ t pt h
    simp [Engine.ancestors] at h
  | succ m ih =>
    intro x c hc hv hp t pt h
    have ht : node.payloadTree[x]? = some c.toKnownPayload := by
      rw [payloadTree_lookup, hc]
      rfl
    have hx : c.toKnownPayload.powTotalDifficulty = none := hp
    simp only [Engine.ancestors, ht, List.findSome?_cons, Option.bind_some, hx] at h
    rcases hg.terminal x c hc hv hp with ⟨p, hpl, hpv, hterm⟩ | hNone
    · cases hpp : p.powTotalDifficulty with
      | none => exact ih _ p hpl hpv hpp t pt h
      | some tot =>
        -- The parent has totals, so the walk stops at it.
        cases m with
        | zero => simp [Engine.ancestors] at h
        | succ m =>
          have htp : node.payloadTree[c.toRecentBlock.header.parentHash]? = some
              p.toKnownPayload := by
            rw [payloadTree_lookup, hpl]
            rfl
          simp [KnownBlock.toKnownPayload, Engine.ancestors, htp, hpp] at h
          subst h
          exact hterm _ _ hpp
    · -- No block has totals, so the walk finds none.
      have hAll : ∀ y : Hash32, (node.payloadTree[y]?).bind (·.powTotalDifficulty) = none := by
        intro y
        rw [payloadTree_lookup]
        cases hy : node.blocks[y]? with
        | none => rfl
        | some d => simp [KnownBlock.toKnownPayload, hNone y d hy]
      simp only [hAll] at h
      rw [List.findSome?_eq_none_iff.mpr (fun _ _ => rfl)] at h
      cases h

/-- On a grounded node, the chain of a known invalid block passes the terminal check.

Otherwise its latest valid hash is zero. -/
private theorem Grounded.terminal_or_zero {hash : Hash32} {b : KnownBlock} (hg : node.Grounded)
    (hb : node.blocks[hash]? = some b) (hInvalid : b.validity = .invalid) :
    chainPassesTerminalCheck node.transition node.payloadTree hash = true ∨
      latestValidHash node.payloadTree hash = some ZERO_HASH := by
  obtain ⟨rest, v, hd, hn⟩ := hg.descent hash b hb hInvalid
  obtain ⟨c, hc, -⟩ := InvalidDescent.not_accepted hd v (by simp)
  obtain ⟨post, hpost⟩ := hd.end_valid
  obtain ⟨c', hc', hv⟩ := validPostState_eq_some_iff.mp hpost
  rw [hc] at hc'
  cases hc'
  have hcv : c.validity.isValid = true := by simp [hv, Validity.isValid]
  have ht : node.payloadTree[v]? = some c.toKnownPayload := by
    rw [payloadTree_lookup, hc]
    rfl
  have hlv : latestValidOnChain node.payloadTree hash = some v := hd.latestValidOnChain hn
  cases hpow : c.powTotalDifficulty with
  | some tot =>
    -- The latest valid block is of proof of work, so the hash is zero.
    exact .inr (latestValidHash_of_isPow hlv ht
      (by simp [KnownPayload.isPow, KnownBlock.toKnownPayload, hpow]))
  | none =>
    -- The blocks of the path have no totals, so the walk reads those from the end on.
    have hlen := hd.length_le hn
    have hNone : (hash :: rest).findSome?
        (fun h => (node.payloadTree[h]?).bind (·.powTotalDifficulty)) = none := by
      rw [List.findSome?_eq_none_iff]
      intro x hx
      obtain ⟨d, hd', hi⟩ := hd.mem_invalid x hx
      have hdp : d.powTotalDifficulty = none := by
        cases hq : d.powTotalDifficulty with
        | none => rfl
        | some _ =>
          have := hg.valid_of_pow x d hd' (by simp [hq])
          simp [hi, Validity.isValid] at this
      simp [payloadTree_lookup, hd', KnownBlock.toKnownPayload, hdp]
    left
    unfold chainPassesTerminalCheck
    rw [latestPow_eq]
    unfold chainOf
    rw [show hash = (hash :: rest).headD v from rfl, hd.ancestors node.payloadTree.size (by omega),
      List.findSome?_append, hNone, Option.none_or]
    split
    · rename_i t pt heq
      exact hg.findSome?_ancestors _ v c hc hcv hpow t pt heq
    · rfl

/-- Validation of an update to a known invalid head leaves the node as it was. -/
private theorem validateHead_of_invalid_head {state : ForkchoiceState}
    {attributes : Option Lean.Json} {b : KnownBlock}
    (hParams : forkchoiceUpdatedParams version params = .ok (state, attributes))
    (hb : node.blocks[state.headBlockHash]? = some b) (hInvalid : b.validity = .invalid) :
    node.validateHead version params = node := by
  obtain ⟨blk, pow, v⟩ := b
  simp only at hInvalid
  subst hInvalid
  simp only [validateHead, hParams]
  generalize node.blocks.size = n
  cases n <;> simp [validateChain, hb]

/-- An invalid answer on a chain ending at the parent names the parent, or zero before Paris. -/
private theorem latestValidHash_of_newPayloadOnChain {transition : TransitionConfiguration}
    {totalDifficulty : Nat} {chain : Execution.Blocks.BlockChain} {checked : CheckedBlock version}
    {parent : RecentBlock} {status : PayloadStatus} {reason : Option PayloadError}
    {next : Option ImportedPayload}
    -- The payload passes the checks before execution, as the block `checked`.
    (hCheck : checkNewPayload chain.config version params = .ok (.ok checked))
    -- The last recent block of the chain is `parent`.
    (hParent : chain.recent.getLast? = some parent)
    -- The method on the chain answers the status `status`.
    (h : newPayloadOnChain transition totalDifficulty chain version params =
      .ok { payloadStatus := status, reason := reason, imported := next })
    -- That status is invalid.
    (hs : status.status = .invalid) :
    -- Its latest valid hash is zero for a parent before Paris, and the parent hash otherwise.
    status.latestValidHash =
      some (if parent.fork < .paris then 0 else checked.block.header.parentHash) := by
  unfold newPayloadOnChain at h
  simp only [hCheck, hParent, bind, Except.bind] at h
  repeat' split at h
  all_goals simp only [pure, Except.pure, Except.ok.injEq] at h
  all_goals obtain ⟨rfl, -, -⟩ := h
  all_goals first
    | (simp at hs; done)
    | (rename_i hlt; exact congrArg some (ite_eq_left hlt).symm)
    | (rename_i hlt; exact congrArg some (ite_eq_right hlt).symm)
    | skip
  -- A parent that fails the terminal check is from before Paris.
  rename_i hT
  have hlt : parent.fork < .paris := by
    simp only [passesTerminalCheck, Bool.or_eq_true, decide_eq_true_eq, not_or] at hT
    exact Nat.lt_of_not_le hT.1
  simp only [hlt, ↓reduceIte]

/-- A new invalid block on a known valid parent has that parent as latest valid hash.

The hash is zero when the parent is from before Paris. -/
private theorem Grounded.latestValidHash_recordBlock_valid {hash : Hash32}
    {blk : (fork : Fork) × Block fork Transaction} {p : KnownBlock}
    {post : Execution.State.State} (hg : node.Grounded)
    (hFresh : ∀ c, node.blocks[hash]? = some c → c.validity.isAccepted = true)
    (hp : node.blocks[blk.2.header.parentHash]? = some p) (hpv : p.validity = .valid post) :
    latestValidHash (node.recordBlock hash ⟨blk, none, .invalid⟩).payloadTree hash =
      some (if p.toRecentBlock.fork < .paris then 0 else blk.2.header.parentHash) := by
  -- The parent is valid, so it is not the new block.
  have hne : blk.2.header.parentHash ≠ hash := by
    intro h
    rw [h] at hp
    have := hFresh p hp
    simp [hpv, Validity.isAccepted] at this
  have hp' : (node.recordBlock hash ⟨blk, none, .invalid⟩).blocks[blk.2.header.parentHash]? =
      some p := by
    rw [recordBlock_lookup_of_ne _ _ hne]
    exact hp
  have hd : (node.recordBlock hash ⟨blk, none, .invalid⟩).InvalidDescent [hash]
      blk.2.header.parentHash :=
    ⟨⟨blk, none, .invalid⟩, by simp [Node.recordBlock], rfl, rfl, post,
      validPostState_eq_some_iff.mpr ⟨p, hp', hpv⟩⟩
  have hn : ([hash] ++ [blk.2.header.parentHash]).Nodup := by
    simp [Ne.symm hne]
  have hl : latestValidOnChain (node.recordBlock hash ⟨blk, none, .invalid⟩).payloadTree hash =
      some blk.2.header.parentHash := hd.latestValidOnChain hn
  have hpow := hg.pow_iff _ p hp
  unfold Engine.latestValidHash
  rw [hl]
  by_cases hlt : p.toRecentBlock.fork < .paris
  · simp [payloadTree_lookup, hp', KnownPayload.isPow, KnownBlock.toKnownPayload, hpow.mpr hlt, hlt]
    ext i h
    simp [ZERO_HASH]
  · have hNone : p.powTotalDifficulty.isSome = false := by
      cases hq : p.powTotalDifficulty.isSome
      · rfl
      · exact absurd (hpow.mp hq) hlt
    simp [payloadTree_lookup, hp', KnownPayload.isPow, KnownBlock.toKnownPayload, hNone, hlt]

/-- A new invalid block on a known invalid parent has the latest valid hash of that parent. -/
private theorem Grounded.latestValidHash_recordBlock_invalid {hash : Hash32}
    {blk : (fork : Fork) × Block fork Transaction} {p : KnownBlock} (hg : node.Grounded)
    (hFresh : ∀ c, node.blocks[hash]? = some c → c.validity.isAccepted = true)
    (hp : node.blocks[blk.2.header.parentHash]? = some p) (hpi : p.validity = .invalid) :
    latestValidHash (node.recordBlock hash ⟨blk, none, .invalid⟩).payloadTree hash =
      latestValidHash node.payloadTree blk.2.header.parentHash := by
  obtain ⟨rest, v, hd, hn⟩ := hg.descent _ p hp hpi
  -- A block that is not accepted is not the new block, so it keeps its entry.
  have hne : ∀ (x : Hash32) c, node.blocks[x]? = some c → c.validity.isAccepted = false →
      x ≠ hash := by
    rintro x c hc ha rfl
    rw [hFresh c hc] at ha
    cases ha
  have hk : ∀ (x : Hash32) c, node.blocks[x]? = some c → c.validity.isAccepted = false →
      (node.recordBlock hash ⟨blk, none, .invalid⟩).blocks[x]? = some c := fun x c hc ha => by
    rw [recordBlock_lookup_of_ne _ _ (hne x c hc ha)]
    exact hc
  have hd' : (node.recordBlock hash ⟨blk, none, .invalid⟩).InvalidDescent
      (hash :: blk.2.header.parentHash :: rest) v :=
    ⟨⟨blk, none, .invalid⟩, by simp [Node.recordBlock], rfl, rfl, InvalidDescent.mono hk hd⟩
  have hn' : (hash :: (blk.2.header.parentHash :: rest) ++ [v]).Nodup := by
    refine List.nodup_cons.mpr ⟨fun hm => ?_, hn⟩
    obtain ⟨d, hd'', hda⟩ := InvalidDescent.not_accepted hd _ hm
    exact hne _ _ hd'' hda rfl
  have h1 :
      latestValidOnChain (node.recordBlock hash ⟨blk, none, .invalid⟩).payloadTree hash = some v :=
    hd'.latestValidOnChain hn'
  have h2 : latestValidOnChain node.payloadTree blk.2.header.parentHash = some v :=
      hd.latestValidOnChain hn
  obtain ⟨c, hc, ha⟩ := InvalidDescent.not_accepted hd v (by simp)
  unfold Engine.latestValidHash
  rw [h1, h2]
  simp [payloadTree_lookup, hc, hk v c hc ha]

/-- On a grounded node, the latest valid hash of the start of a path of invalid blocks is its end.

It is zero instead when that end is a block of proof of work, from before Paris. -/
theorem InvalidDescent.latestValidHash {l : List Hash32} {v : Hash32} (hg : node.Grounded)
    -- A path of invalid blocks `l` down to the valid block `v`, with no repeat.
    (h : node.InvalidDescent l v) (hn : (l ++ [v]).Nodup) :
    -- The node knows `v` as a block `c`,
    ∃ c, node.blocks[v]? = some c ∧
      -- and the latest valid hash is `v`, or zero when `c` is from before Paris.
      latestValidHash node.payloadTree (l.headD v) =
        some (if c.toRecentBlock.fork < .paris then ZERO_HASH else v) := by
  obtain ⟨c, hc, -⟩ := InvalidDescent.not_accepted h v (by simp)
  refine ⟨c, hc, ?_⟩
  unfold Engine.latestValidHash
  rw [h.latestValidOnChain hn]
  simp [payloadTree_lookup, hc, KnownBlock.toKnownPayload, KnownPayload.isPow,
    ← hg.pow_iff v c hc]

/-- On a grounded node, the latest valid hash of a known invalid block stays in later nodes. -/
theorem Reachable.latestValidHash {later : Node} {hash : Hash32} {b : KnownBlock}
    (hg : node.Grounded) (hb : node.blocks[hash]? = some b) (hInvalid : b.validity = .invalid)
    (hr : Reachable node later) :
    latestValidHash later.payloadTree hash = latestValidHash node.payloadTree hash := by
  obtain ⟨rest, v, hd, hn⟩ := hg.descent hash b hb hInvalid
  have hk : ∀ (x : Hash32) c, node.blocks[x]? = some c → c.validity.isAccepted = false →
      later.blocks[x]? = some c := fun x c hc ha => hr.lookup hc ha
  have hd' : later.InvalidDescent (hash :: rest) v := InvalidDescent.mono hk hd
  -- The end of the path is the latest valid block in both nodes, with the same entry.
  obtain ⟨c, hc, ha⟩ := InvalidDescent.not_accepted hd v (by simp)
  unfold Engine.latestValidHash
  rw [show hash = (hash :: rest).headD v from rfl, hd.latestValidOnChain hn,
      hd'.latestValidOnChain hn]
  simp [payloadTree_lookup, hc, hk v c hc ha]

/-- An update to a known invalid head is invalid, with the latest valid hash of the head.

On a grounded node, a failed terminal block check gives a zero latest valid hash.

So the answer is the same either way.

The update leaves the node as it was. -/
theorem forkchoiceUpdatedStep_of_invalid_head_of_grounded {state : ForkchoiceState}
    -- The attributes of the request, and the known block of its head.
    {attributes : Option Lean.Json} {b : KnownBlock}
    -- The node is grounded.
    (hg : node.Grounded)
    -- The parameters decode to the forkchoice state `state` and the attributes `attributes`.
    (hParams : forkchoiceUpdatedParams version params = .ok (state, attributes))
    -- The node knows the head of that state as `b`.
    (hb : node.blocks[state.headBlockHash]? = some b)
    -- The node knows that head as invalid.
    (hInvalid : b.validity = .invalid) :
    -- The update is invalid with the latest valid hash of its chain, and leaves the node as it was.
    node.forkchoiceUpdatedStep version params =
      (.ok
          { payloadStatus :=
              { status := .invalid
                latestValidHash := latestValidHash node.payloadTree state.headBlockHash }
            payloadId := none },
        node) := by
  have hV := validateHead_of_invalid_head hParams hb hInvalid
  have hNot : node.headAccepted version params = false := by
    simp [headAccepted, hParams, hb, hInvalid, Validity.isAccepted]
  have hTree : node.payloadTree[state.headBlockHash]? = some b.toKnownPayload := by
    rw [payloadTree_lookup, hb]
    rfl
  cases hT : chainPassesTerminalCheck node.transition node.payloadTree state.headBlockHash with
  | false =>
    -- The check fails, and then the latest valid hash is zero too.
    have hZ : latestValidHash node.payloadTree state.headBlockHash = some ZERO_HASH := by
      rcases hg.terminal_or_zero hb hInvalid with h | h
      · rw [hT] at h
        cases h
      · exact h
    have hf := forkchoiceUpdated_of_not_terminal (finalized := node.finalized) hTree hT
    rw [hZ]
    simp [forkchoiceUpdatedStep, hV, hNot, forkchoiceUpdatedOnValidatedHead, appliedForkchoiceState,
        forkchoiceUpdatedCall,
      hParams, hf, bind, Except.bind, pure, Except.pure, forkchoiceUpdatedResponse, Functor.map,
      Except.map]
  | true =>
    have h := forkchoiceUpdatedStep_of_invalid_head hParams hb hInvalid (by rw [hV]; exact hT)
    rw [hV] at h
    exact h

/-- An `INVALID` answer to a payload carries the latest valid hash of the payload in the next node.

The node is grounded, and the payload passes the checks with the hash of its block. -/
theorem newPayloadStep_latestValidHash {checked : CheckedBlock version} {hash : Hash32}
    {latest : Option Hash32} {reason : Option PayloadError} {next : Node}
    -- The node is grounded.
    (hg : node.Grounded)
    -- The payload passes the checks before execution, as the block `checked`.
    (hCheck : checkNewPayload node.config version params = .ok (.ok checked))
    -- The block has the hash `hash`.
    (hHash : checked.block.header.hash = .ok hash)
    -- The step on the payload answers `INVALID` with the hash `latest`, and gives the node `next`.
    (h : node.newPayloadStep version params =
      (.ok { payloadStatus := { status := .invalid, latestValidHash := latest }, reason := reason },
        next)) :
    -- The hash `latest` is the latest valid hash of the payload in the node `next`.
    latest = latestValidHash next.payloadTree hash := by
  by_cases hFresh : ∀ c, node.blocks[hash]? = some c → c.validity.isAccepted = true
  · rw [newPayloadStep_of_fresh hCheck hHash hFresh] at h
    simp only [newPayloadOnParent] at h
    split at h
    · rename_i blk pow post hp
      split at h
      · -- The payload runs on its valid parent, which is the head.
        simp only [executeOn] at h
        split at h
        · simp at h
        · rename_i answer hOn
          obtain ⟨st, re, nx⟩ := answer
          simp only [Prod.mk.injEq, Except.ok.injEq, NewPayloadOnChainAnswer.toAnswer] at h
          obtain ⟨⟨rfl, -⟩, rfl⟩ := h
          -- An invalid answer brings back no block, so the payload is recorded as invalid.
          cases nx with
          | some bp =>
            obtain ⟨b', post'⟩ := bp
            have := (valid_iff_of_newPayloadOnChain hOn).mpr ⟨_, _, rfl⟩
            cases this
          | none =>
            have hl := latestValidHash_of_newPayloadOnChain (chain := node.chainAt _ post) hCheck
              (recentTo_getLast? hp) hOn rfl
            simp only at hl
            rw [hl]
            simp only [recordExecution, ↓reduceIte]
            exact (hg.latestValidHash_recordBlock_valid (blk := ⟨checked.fork, checked.block⟩)
              (p := ⟨blk, pow, .valid post⟩) hFresh hp rfl).symm
      · simp at h
    · simp at h
    · -- The parent is invalid.
      rename_i blk pow hp
      simp only [Prod.mk.injEq, Except.ok.injEq] at h
      obtain ⟨⟨⟨-, rfl⟩, -⟩, rfl⟩ := h
      exact (hg.latestValidHash_recordBlock_invalid (blk := ⟨checked.fork, checked.block⟩)
        (p := ⟨blk, pow, .invalid⟩) hFresh hp rfl).symm
    · simp at h
  · simp only [Classical.not_forall] at hFresh
    obtain ⟨⟨blk, pow, v⟩, hk, hv⟩ := hFresh
    cases v with
    | valid post =>
      rw [newPayloadStep_of_known_valid hCheck hHash hk rfl] at h
      simp at h
    | invalid =>
      rw [newPayloadStep_of_known_invalid hCheck hHash hk rfl] at h
      simp only [Prod.mk.injEq, Except.ok.injEq] at h
      obtain ⟨⟨⟨-, rfl⟩, -⟩, rfl⟩ := h
      rfl
    | accepted v' p' => simp [Validity.isAccepted] at hv

/-- A later update to a payload answered `INVALID` repeats the latest valid hash of that answer. -/
theorem forkchoiceUpdatedStep_of_newPayloadStep_invalid {config : ChainConfig}
    {transition : TransitionConfiguration} {anchor : RecentBlock} {post : Execution.State.State}
    {total : Nat} {start next later : Node} {checked : CheckedBlock version} {hash : Hash32}
    {latest : Option Hash32} {reason : Option PayloadError} {version' : Nat}
    {params' : Lean.Json} {state : ForkchoiceState} {attributes : Option Lean.Json}
    -- The node `start` knows only the block `anchor`, valid with the state `post`, as its head.
    (hStart : Node.ofAnchor config transition anchor post total = some start)
    -- The steps reach `node` from `start`.
    (hr : Reachable start node)
    -- The payload passes the checks before execution, as the block `checked`.
    (hCheck : checkNewPayload node.config version params = .ok (.ok checked))
    -- The block has the hash `hash`.
    (hHash : checked.block.header.hash = .ok hash)
    -- The step on the payload answers `INVALID` with the hash `latest`, and gives the node `next`.
    (h : node.newPayloadStep version params =
      (.ok { payloadStatus := { status := .invalid, latestValidHash := latest }, reason := reason },
        next))
    -- The steps reach `later` from `next`.
    (hLater : Reachable next later)
    -- The parameters of the update parse, with the forkchoice state `state`.
    (hParams : forkchoiceUpdatedParams version' params' = .ok (state, attributes))
    -- That state names the payload as the head.
    (hHead : state.headBlockHash = hash) :
    -- The update answers `INVALID` with `latest`, no payload ID, and leaves the node as it was.
    later.forkchoiceUpdatedStep version' params' =
      (.ok
          { payloadStatus := { status := .invalid, latestValidHash := latest }
            payloadId := none },
        later) := by
  have hg0 := grounded_of_ofAnchor hStart
  have hc0 := consistent_of_ofAnchor hStart
  -- The answer names the latest valid hash of the payload in the next node.
  have hE := newPayloadStep_latestValidHash (hr.grounded hg0 hc0) hCheck hHash h
  have hNext : Reachable start next := by
    have := Reachable.newPayload version params hr
    rwa [h] at this
  have hgN : next.Grounded := hNext.grounded hg0 hc0
  have hgL : later.Grounded := hLater.grounded hgN (hNext.consistent hc0)
  -- The payload is known as invalid in the next node, and stays so in the later one.
  obtain ⟨b, hb, hi⟩ := newPayloadStep_invalid_known hCheck hHash h rfl
  have hbL := hLater.invalid hb hi
  subst hHead
  rw [hE, ← Reachable.latestValidHash hgN hb hi hLater]
  exact forkchoiceUpdatedStep_of_invalid_head_of_grounded hgL hParams hbL hi

end Node

end EthLib.Engine
