module

public import EthLib.Execution.Proofs.Transactions.Depth

/-!
# Proofs: from Tangerine Whistle, a frame below a fixed gas is at depth at most 1023

From Tangerine Whistle, each level pays at least 100.

It then passes on at most all but one 64th, by [EIP-150][eip150].

Derived here: a message with at most 63,200,327,684 execution gas has no frame deeper than 1023.

So the depth check at 1024 never fires there, at any fork from Tangerine Whistle.

[eip150]: https://eips.ethereum.org/EIPS/eip-150#specification
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State (BlockState)

variable {σ : Type}

/-- Levels add up: `a + b` levels from `G` are `b` levels from the bound after `a`. -/
private theorem gasAtDepth_add' (G a b : Nat) :
    gasAtDepth G (a + b) = gasAtDepth (gasAtDepth G a) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    show maxMessageCallGas (gasAtDepth G (a + b) - 100) =
      maxMessageCallGas (gasAtDepth (gasAtDepth G a) b - 100)
    rw [ih]

/-- With 63,200,327,684 gas, a frame at depth 1023 holds less than 100 gas, too little to call. -/
theorem gasAtDepth_twLimit_lt : gasAtDepth 63200327684 1023 < 100 := by
  -- The bound every 25 levels, then 23 more levels from 2,877 gas.
  have e1 : gasAtDepth 63200327684 25 = 42631802570 := by decide
  have e2 : gasAtDepth 63200327684 50 = 28757296281 := by
    rw [gasAtDepth_add' _ 25 25, e1]
    decide
  have e3 : gasAtDepth 63200327684 75 = 19398242893 := by
    rw [gasAtDepth_add' _ 50 25, e2]
    decide
  have e4 : gasAtDepth 63200327684 100 = 13085089940 := by
    rw [gasAtDepth_add' _ 75 25, e3]
    decide
  have e5 : gasAtDepth 63200327684 125 = 8826550259 := by
    rw [gasAtDepth_add' _ 100 25, e4]
    decide
  have e6 : gasAtDepth 63200327684 150 = 5953950730 := by
    rw [gasAtDepth_add' _ 125 25, e5]
    decide
  have e7 : gasAtDepth 63200327684 175 = 4016237646 := by
    rw [gasAtDepth_add' _ 150 25, e6]
    decide
  have e8 : gasAtDepth 63200327684 200 = 2709152562 := by
    rw [gasAtDepth_add' _ 175 25, e7]
    decide
  have e9 : gasAtDepth 63200327684 225 = 1827457831 := by
    rw [gasAtDepth_add' _ 200 25, e8]
    decide
  have e10 : gasAtDepth 63200327684 250 = 1232710321 := by
    rw [gasAtDepth_add' _ 225 25, e9]
    decide
  have e11 : gasAtDepth 63200327684 275 = 831523166 := by
    rw [gasAtDepth_add' _ 250 25, e10]
    decide
  have e12 : gasAtDepth 63200327684 300 = 560902224 := by
    rw [gasAtDepth_add' _ 275 25, e11]
    decide
  have e13 : gasAtDepth 63200327684 325 = 378354762 := by
    rw [gasAtDepth_add' _ 300 25, e12]
    decide
  have e14 : gasAtDepth 63200327684 350 = 255217306 := by
    rw [gasAtDepth_add' _ 325 25, e13]
    decide
  have e15 : gasAtDepth 63200327684 375 = 172154889 := by
    rw [gasAtDepth_add' _ 350 25, e14]
    decide
  have e16 : gasAtDepth 63200327684 400 = 116125101 := by
    rw [gasAtDepth_add' _ 375 25, e15]
    decide
  have e17 : gasAtDepth 63200327684 425 = 78330187 := by
    rw [gasAtDepth_add' _ 400 25, e16]
    decide
  have e18 : gasAtDepth 63200327684 450 = 52835615 := by
    rw [gasAtDepth_add' _ 425 25, e17]
    decide
  have e19 : gasAtDepth 63200327684 475 = 35638244 := by
    rw [gasAtDepth_add' _ 450 25, e18]
    decide
  have e20 : gasAtDepth 63200327684 500 = 24037752 := by
    rw [gasAtDepth_add' _ 475 25, e19]
    decide
  have e21 : gasAtDepth 63200327684 525 = 16212634 := by
    rw [gasAtDepth_add' _ 500 25, e20]
    decide
  have e22 : gasAtDepth 63200327684 550 = 10934199 := by
    rw [gasAtDepth_add' _ 525 25, e21]
    decide
  have e23 : gasAtDepth 63200327684 575 = 7373627 := by
    rw [gasAtDepth_add' _ 550 25, e22]
    decide
  have e24 : gasAtDepth 63200327684 600 = 4971842 := by
    rw [gasAtDepth_add' _ 575 25, e23]
    decide
  have e25 : gasAtDepth 63200327684 625 = 3351718 := by
    rw [gasAtDepth_add' _ 600 25, e24]
    decide
  have e26 : gasAtDepth 63200327684 650 = 2258862 := by
    rw [gasAtDepth_add' _ 625 25, e25]
    decide
  have e27 : gasAtDepth 63200327684 675 = 1521676 := by
    rw [gasAtDepth_add' _ 650 25, e26]
    decide
  have e28 : gasAtDepth 63200327684 700 = 1024408 := by
    rw [gasAtDepth_add' _ 675 25, e27]
    decide
  have e29 : gasAtDepth 63200327684 725 = 688974 := by
    rw [gasAtDepth_add' _ 700 25, e28]
    decide
  have e30 : gasAtDepth 63200327684 750 = 462707 := by
    rw [gasAtDepth_add' _ 725 25, e29]
    decide
  have e31 : gasAtDepth 63200327684 775 = 310079 := by
    rw [gasAtDepth_add' _ 750 25, e30]
    decide
  have e32 : gasAtDepth 63200327684 800 = 207121 := by
    rw [gasAtDepth_add' _ 775 25, e31]
    decide
  have e33 : gasAtDepth 63200327684 825 = 137673 := by
    rw [gasAtDepth_add' _ 800 25, e32]
    decide
  have e34 : gasAtDepth 63200327684 850 = 90828 := by
    rw [gasAtDepth_add' _ 825 25, e33]
    decide
  have e35 : gasAtDepth 63200327684 875 = 59227 := by
    rw [gasAtDepth_add' _ 850 25, e34]
    decide
  have e36 : gasAtDepth 63200327684 900 = 37912 := by
    rw [gasAtDepth_add' _ 875 25, e35]
    decide
  have e37 : gasAtDepth 63200327684 925 = 23532 := by
    rw [gasAtDepth_add' _ 900 25, e36]
    decide
  have e38 : gasAtDepth 63200327684 950 = 13833 := by
    rw [gasAtDepth_add' _ 925 25, e37]
    decide
  have e39 : gasAtDepth 63200327684 975 = 7291 := by
    rw [gasAtDepth_add' _ 950 25, e38]
    decide
  have e40 : gasAtDepth 63200327684 1000 = 2877 := by
    rw [gasAtDepth_add' _ 975 25, e39]
    decide
  rw [gasAtDepth_add' _ 1000 23, e40]
  decide

/-- From Tangerine Whistle, a run with at most 63,200,327,684 gas keeps an invariant needed to 1023.

The invariant is needed only at depth at most 1023, and the gas is the execution gas of the message.
-/
theorem processTransactionWith_inv_of_tangerineWhistle_depth {fork : Fork}
    -- The fork is Tangerine Whistle or later.
    (hfork : .tangerineWhistle ≤ fork)
    -- The bound `G` on the execution gas, at most 63,200,327,684, and the invariant of the record.
    {G : Nat} (small : G ≤ 63200327684) (inv : σ → Prop)
    -- The update of the record at each event, at every meter.
    (f : {Meter : Type} → [GasMeter Meter] → RunEvent fork Meter → σ → σ)
    -- A step keeps the invariant at depth at most 1023 with at most `G` gas, memory included.
    (keeps : ∀ {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] (evm : Evm fork Meter)
      result s, evm.message.depth ≤ 1023 → framePotential evm ≤ G →
      inv s → inv (f (.step evm result) s))
    -- At every meter, the end of every message keeps the invariant.
    (ends : ∀ {Meter : Type} [GasMeter Meter] (child : Evm fork Meter) s, inv s →
      inv (f (.ended child) s))
    -- Fix the environment, the block state, the transaction, the precompiles and the lifted rules.
    (env : BlockEnvironment fork) (block : BlockState) (included : Included) (tx : Transaction)
    (precompiles : Address → Option Address) (lifted : LiftedRules)
    -- The update of the record at the refund of the authorizations.
    (authorize : Nat → σ → σ)
    -- That update keeps the invariant at any refund.
    (authorizes : ∀ refund s, inv s → inv (authorize refund s))
    -- The transaction gives its message at most `G` execution gas.
    (gas : (allocateGas fork tx included.intrinsicGas lifted).execution ≤ G)
    -- The record starts as `s`, which keeps the invariant, and `r` names the result.
    {s : σ} (start : inv s) {r : TransactionOutput × σ}
    -- The observed run of the transaction succeeds with `r`.
    (run : processTransactionWith (M := StateT σ (Except EvmError))
      (fun event => modify (f event)) env block included tx precompiles lifted
      (fun refund => modify (authorize refund)) s = .ok r) :
    -- The final record keeps the invariant.
    inv r.2 := by
  -- No frame below depth 1023 has a level above it that held 100 gas.
  refine processTransactionWith_inv_of_gasAtDepth hfork inv f
    (fun evm result s held above => keeps evm result s ?_ ?_) ends env block included tx
    precompiles lifted authorize authorizes gas start run
  · refine Nat.le_of_not_lt fun deep => ?_
    rcases above with h | h
    · omega
    · have := gasAtDepth_anti G (show 1023 ≤ evm.message.depth - 1 by omega)
      have := gasAtDepth_mono small 1023
      have := gasAtDepth_twLimit_lt
      omega
  · exact Nat.le_trans held (gasAtDepth_anti _ (Nat.zero_le _))

end EthLib.Execution.Transactions
