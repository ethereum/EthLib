module

public import EthLib.Execution.Proofs.Blocks.SystemCall
public import EthLib.Execution.Proofs.Evm.Instructions.Static
public import Mathlib.Logic.Relation

/-!
# Proofs: the system calls at one position share their created accounts

From Hegotá, the system calls at one position of the access list share their created accounts.

They share them only for the check of a source of SETCODEFROM.

An account that one of them creates counts as created in each later one.

So it is no valid source of SETCODEFROM there.

[EIP-8298][eip8298] states this rule.

[eip8298]: https://github.com/ethereum/EIPs/blob/06f4e92ed06a8a123e39df4e437119583b621e86/EIPS/eip-8298.md#deferred-effect
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State (TransactionState)

variable {fork : Fork}

/-- A new position of the body starts with no created account. -/
@[simp] theorem BodyState.created_beginIndex (body : BodyState) (index : Nat) :
    (body.beginIndex index).created = ∅ :=
  rfl

/-- A call that joins the body adds the accounts that it created to those of its position. -/
theorem BodyState.created_join {body body' : BodyState} {tx : TransactionState}
    (h : body.join tx = .ok body') : body'.created = body.created ∪ tx.createdAccounts := by
  obtain ⟨_, -, rfl⟩ := BodyState.join_eq_ok h
  rfl

/-- One call joins the first body and gives the second. -/
def BodyState.JoinStep (body body' : BodyState) : Prop :=
  ∃ tx, body.join tx = .ok body'

/-- A later body at the same position keeps every created account of an earlier one.

Zero or more calls join the earlier body and give the later one. -/
theorem BodyState.created_subset_of_joins {body later : BodyState}
    (h : Relation.ReflTransGen BodyState.JoinStep body later) {address : Address}
    (mem : address ∈ body.created) : address ∈ later.created := by
  induction h with
  | refl => exact mem
  | tail _ step ih =>
    obtain ⟨_, hjoin⟩ := step
    rw [BodyState.created_join hjoin]
    exact Std.ExtTreeSet.mem_union_of_left ih

/-- From Hegotá, the message of a system call counts as created the accounts that it carries. -/
theorem createdEarlier_systemMessage (hfork : .hegota ≤ fork) (env : BlockEnvironment fork)
    (created : Std.ExtTreeSet Address) (target : Address) (data : ByteArray) :
    (systemMessage env created target data).txEnv.createdEarlier = created := by
  simp only [systemMessage, show fork ≥ .hegota from hfork, ↓reduceIte]

/-- Before Hegotá, the message of a system call counts no account as created. -/
theorem createdEarlier_systemMessage_of_lt_hegota (hfork : fork < .hegota)
    (env : BlockEnvironment fork) (created : Std.ExtTreeSet Address) (target : Address)
    (data : ByteArray) : (systemMessage env created target data).txEnv.createdEarlier = ∅ := by
  simp only [systemMessage, show ¬fork ≥ .hegota from Nat.not_le_of_lt hfork, ↓reduceIte]

/-- From Hegotá, an account that a call created is no valid source in any later system call.

The later call runs at the same position, after the earlier call and zero or more others joined.

The frame `evm` is any frame that runs in the transaction environment of the later call.

Each frame of that call does: a step keeps the message, and a child message copies it. -/
theorem validSource_of_created_earlier (hfork : .hegota ≤ fork) {body body' later : BodyState}
    {tx : TransactionState} (hjoin : body.join tx = .ok body')
    (hlater : Relation.ReflTransGen BodyState.JoinStep body' later) {address : Address}
    (hcreated : address ∈ tx.createdAccounts) {env : BlockEnvironment fork} {target : Address}
    {data : ByteArray} {Meter : Type} {evm : Evm fork Meter}
    (henv : evm.message.txEnv = (systemMessage env later.created target data).txEnv) :
    validSource evm address ≠ .ok true := by
  intro hvalid
  refine not_mem_createdEarlier_of_validSource hvalid ?_
  rw [henv, createdEarlier_systemMessage hfork]
  refine BodyState.created_subset_of_joins hlater ?_
  rw [BodyState.created_join hjoin]
  exact Std.ExtTreeSet.mem_union_of_right hcreated

end EthLib.Execution.Blocks
