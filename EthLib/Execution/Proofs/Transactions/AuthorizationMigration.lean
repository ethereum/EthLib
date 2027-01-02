module

public import EthLib.Execution.Proofs.Evm.Call.DelegateTrace
public import EthLib.Execution.Proofs.Transactions.Failed
public import EthLib.Execution.Proofs.Transactions.Inclusion
public import EthLib.Execution.Proofs.Transactions.Observe
import EthLib.Execution.Proofs.Evm.Call.ToDelete
import EthLib.Execution.Proofs.Evm.Call.Reads
import EthLib.Execution.Proofs.Transactions.EcdsaDisabled
import EthLib.Execution.Proofs.Transactions.StorageInvariant

/-!
# From ECDSA to a wallet in one type-4 transaction

[EIP-7702][auth] installs the first delegate before execution.

[SETSELFDELEGATE][set] can disable ECDSA in that same transaction.

[auth]: https://eips.ethereum.org/EIPS/eip-7702#behavior
[set]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-7851.md#setselfdelegate
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State
open EthLib.Cryptography.Hash.Keccak (keccak256)

variable {fork : Fork} {env : BlockEnvironment fork} {block : BlockState}
  {included : Included} {tx : Transaction} {out : TransactionOutput}
  {authority : Address} {auth : Authorization} {t : DelegateTrace}

/-- In a transaction with a recipient, follow an authority from the first frame.

A halt in preparation or entry into a child creation gives no trace. -/
def observeDelegation (authority : Address) (env : BlockEnvironment fork) (block : BlockState)
    (included : Included) (tx : Transaction) :
    Except EvmError (TransactionOutput × Option DelegateTrace) :=
  -- The refund hook starts the trace only after the authorizations and entry charges succeed.
  processTransactionWith (M := StateT (Option DelegateTrace) (Except EvmError))
    (fun e => modify (DelegateTrace.record authority e)) env block included tx some {}
    (fun _ => modify (fun _ => some {})) none

private theorem prepared {recipient : Address} {msg : Message fork} {bought : TransactionState}
    {sub : Substate} {paid : Std.ExtTreeSet Address} {first : FirstFrame fork StateGasMeter}
    -- The first frame runs a call.
    (target : msg.target = some recipient)
    -- Preparation with one authorization succeeds.
    (prep : prepareFirstFrame env.chainId.toNat msg bought sub [auth] paid = .ok first)
    -- The chain ID applies here and the nonce is below its maximum.
    (scope : authorizationInScope env.chainId.toNat auth = true)
    -- The signature recovers the authority.
    (signed : recoverAuthority auth = some authority)
    -- The authorization installs a delegate instead of clearing the code.
    (delegate : auth.address ≠ NULL_ADDRESS)
    -- The code and nonce allow the authority to accept the authorization.
    (accepts : authorityAccepts bought authority auth = .ok true)
    -- The authorized indicator has a different hash from empty code.
    (ne : keccak256 (delegationIndicator auth.address) ≠ EMPTY_CODE_HASH) :
    -- The authorized code is already visible at entry.
    HoldsCode authority (delegationIndicator auth.address) first.state ∧
      -- The authorization has spent its nonce.
      (first.state.getAccount authority).nonce = auth.nonce + 1 ∧
      -- No account has joined the deletion set.
      first.substate.accountsToDelete = sub.accountsToDelete := by
  obtain ⟨done, applied, read, _, _, hr, -, -, branches⟩ :=
    prepareFirstFrame_call_eq_ok target prep
  simp only [applyAuthorizations, List.foldlM_cons, List.foldlM_nil, bind_ok_iff,
    pure, Except.pure, Except.ok.injEq] at applied
  obtain ⟨final, applied, rfl⟩ := applied
  have account := authority_applyAuthorization applied scope signed accepts
  have bytes : delegationCode auth = delegationIndicator auth.address :=
    ite_eq_right delegate
  have state : HoldsCode authority (delegationIndicator auth.address) final.state ∧
      (final.state.getAccount authority).nonce = auth.nonce + 1 := by
    rw [← bytes]
    refine ⟨⟨by rw [account], ?_⟩, ?_⟩
    · obtain ⟨_, _, _, -, hd, eq⟩ :=
        applyAuthorization_of_accepts_eq_ok applied scope signed accepts
      rw [eq]
      exact getCode_delegate_self hd (bytes ▸ ne)
    · rw [account]
      exact congrArg (· + 1) (nonce_of_authorityAccepts accepts)
  -- Looking up the recipient and its delegate adds reads but keeps the authorized account.
  rcases branches with ⟨-, rfl⟩ | ⟨_, _, _, -, -, -, rfl⟩ <;>
    rw [hr] <;> split <;> exact ⟨state.1, state.2, rfl⟩

private def Result (authority : Address) (auth : Authorization) (t : DelegateTrace)
    (state : TransactionState) (error : Option EvmError) : Prop :=
  match error with
  | some _ => HoldsCode authority (delegationIndicator auth.address) state ∧
      (state.getAccount authority).nonce = auth.nonce + 1
  | none =>
    let code := DelegateTrace.code (delegationIndicator auth.address) t.last
    (state.getAccount authority).codeHash = keccak256 code ∧
      (keccak256 code ≠ EMPTY_CODE_HASH → IndicatorsApartFrom code →
        state.getCode (keccak256 code) = .ok code)

private theorem observedCall {recipient : Address} {msg : Message fork} {bought : TransactionState}
    {sub : Substate} {paid : Std.ExtTreeSet Address} {output : CallOutput}
    -- The trace starts when the call finishes preparation.
    (run : processMessageCallWith (Meter := StateGasMeter)
        (M := StateT (Option DelegateTrace) (Except EvmError))
        (fun e => modify (DelegateTrace.record authority e)) env.chainId.toNat msg bought sub
        [auth] paid (fun _ => modify (fun _ => some {})) none = .ok (output, some t))
    -- The call runs from Hegotá with a recipient.
    (hf : .hegota ≤ fork) (target : msg.target = some recipient)
    -- The chain ID applies here and the nonce is below its maximum.
    (scope : authorizationInScope env.chainId.toNat auth = true)
    -- The signature recovers the authority.
    (signed : recoverAuthority auth = some authority)
    -- The authorization installs a delegate instead of clearing the code.
    (delegate : auth.address ≠ NULL_ADDRESS)
    -- The code and nonce allow the authority to accept the authorization.
    (accepts : authorityAccepts bought authority auth = .ok true)
    -- The authorized indicator has a different hash from empty code.
    (ne : keccak256 (delegationIndicator auth.address) ≠ EMPTY_CODE_HASH)
    -- The transaction starts with no pending writes or deletions.
    (pending : bought.pendingCode = ∅) (empty : sub.accountsToDelete = ∅) :
    -- The account survives the deletion pass.
    1 ≤ (output.state.getAccount authority).nonce ∧ authority ∉ output.accountsToDelete ∧
      -- The call has the code and nonce required by its outcome.
      Result authority auth t output.state output.error := by
  rw [processMessageCallWith] at run
  rcases hp : prepareFirstFrame (Meter := StateGasMeter) env.chainId.toNat msg bought sub
      [auth] paid with ⟨e, read⟩ | first <;> rw [hp] at run
  · by_cases aborts : e.aborts <;>
      simp only [aborts, ↓reduceIte, Bool.false_eq_true] at run <;> cases run
  obtain ⟨raw, nonce, marks⟩ := prepared target hp scope signed delegate accepts ne
  have pos : 1 ≤ (first.state.getAccount authority).nonce := by
    rw [nonce]
    have guard := UInt64.ne_of_lt (nonce_lt_of_authorizationInScope scope)
    rw [UInt64.le_iff_toNat_le, nonce_add_one_toNat guard]
    simp
  simp only [target] at run
  obtain ⟨⟨_, _⟩, start, rest⟩ := stateT_bind_eq_ok run
  cases start
  obtain ⟨⟨⟨evm, held⟩, s⟩, observed, endRun⟩ := stateT_bind_eq_ok rest
  cases endRun
  have plain := processMessageWith_modify (DelegateTrace.record authority) first.message
    first.state first.substate first.meter first.held (some {})
  rw [observed] at plain
  have call : processMessage fork first.message first.state first.substate first.meter first.held =
      .ok ⟨evm, held⟩ := plain.symm
  rw [CallOutput.ofFrame]
  split
  -- The failed frame rolls back to the prepared state, after the nonce was spent.
  · rename_i failed
    obtain ⟨accounts, codes⟩ := processMessage_reads_of_error call failed
    have eq := accounts.getAccount_eq (address := authority) List.not_mem_nil
    cases err : evm.error with
    | none => simp [err] at failed
    | some e =>
      refine ⟨?_, by simp, ⟨?_, ?_⟩, ?_⟩
      · exact eq ▸ pos
      · exact eq ▸ raw.1
      · exact (codes _).trans raw.2
      · exact eq ▸ nonce
  · rename_i success
    obtain ⟨positive, code⟩ := DelegateTrace.write_of_observed hf observed raw pos
      ((pendingCode_prepareFirstFrame hp).trans pending) (Option.not_isSome_iff_eq_none.mp success)
    exact ⟨positive, not_mem_accountsToDelete_processMessage hf call
      (fun x => by rw [marks, empty]; simp) authority, code⟩

private abbrev Watch := StateT (Option DelegateTrace) (Except EvmError)

private theorem lifted {α β : Type} {x : Except EvmError α} {f : α → Watch β} {s r}
    (run : (liftExcept x >>= f) s = .ok r) : ∃ a, x = .ok a ∧ f a s = .ok r := by
  cases x with
  | error => cases run
  | ok a => exact ⟨a, rfl, run⟩

private theorem settle {output : CallOutput} {state final : TransactionState}
    {gas refund used : Nat} {sender : Address}
    -- The sender and beneficiary receive the settlement payments.
    (pay : settleGas env output.state sender tx gas refund = .ok (state, used))
    -- The deletion pass returns the final state.
    (del : deleteAccounts fork state output = .ok final)
    -- The nonce keeps the authority from being empty.
    (pos : 1 ≤ (output.state.getAccount authority).nonce)
    -- The frame left no deletion mark for this account.
    (kept : authority ∉ output.accountsToDelete)
    -- The call returned the expected code and nonce.
    (before : Result authority auth t output.state output.error) :
    -- Both still hold after settlement and deletion.
    Result authority auth t final output.error := by
  obtain ⟨-, nonce, hash, -, -, codes⟩ := settleGas_accounts pay authority
  have acc := getAccount_deleteAccounts del (nonce ▸ pos) kept
  have code : final.getCode = output.state.getCode :=
    funext fun k => (getCode_deleteAccounts del k).trans (codes k)
  unfold Result at before ⊢
  cases err : output.error <;> rw [err] at before <;>
    simp only [HoldsCode, acc, nonce, hash, code] <;> exact before

private theorem excluded {delegate : Address}
    (stored : HoldsCode authority (ecdsaDisabledIndicator delegate) out.state)
    {next : Transaction} {used : BlockGas} {inc : Included}
    (check : checkInclusion env.chainId env used (.ofBlock out.block) next = .ok inc) :
    inc.sender ≠ authority := by
  obtain ⟨steps, rfl⟩ := checkInclusion_steps check
  intro eq
  change steps.sender = authority at eq
  have denied := checkSender_ne_ok_of_isEcdsaDisabledDelegation
    (fork := fork) (tx := next) (sender := steps.sender) (state := .ofBlock out.block)
    (code := ecdsaDisabledIndicator delegate)
  apply denied _ (isEcdsaDisabledDelegation_ecdsaDisabledIndicator delegate) false
    steps.checkSender_ok
  obtain ⟨acc, -, read, -⟩ := block_of_output out authority default
    (keccak256 (ecdsaDisabledIndicator delegate))
  rw [eq, TransactionState.getAccount, acc]
  unfold HoldsCode at stored
  rw [TransactionState.getAccount] at stored
  rw [stored.1, read]
  exact stored.2

/-- One type-4 call can install a delegate and disable the authority's ECDSA key. -/
theorem processTransaction_authorization_migration {used : BlockGas}
    -- The fork supports SETSELFDELEGATE.
    (hf : .hegota ≤ fork)
    -- The transaction passes the ordinary inclusion checks.
    (check : checkInclusion env.chainId env used (.ofBlock block) tx = .ok included)
    -- Only type 4 carries this list.
    (list : tx.authorizations = [auth])
    -- The authority starts without code.
    (empty : (TransactionState.ofBlock block).getAccountCode authority = .ok .empty)
    -- The chain ID applies here and the nonce is below its maximum.
    (scope : authorizationInScope env.chainId.toNat auth = true)
    -- The signature recovers the authority.
    (signed : recoverAuthority auth = some authority)
    -- The authorization installs a delegate instead of clearing the code.
    (delegate : auth.address ≠ NULL_ADDRESS)
    -- Buying gas spends a nonce first if the authority sends the transaction.
    (nonce : auth.nonce = ((TransactionState.ofBlock block).getAccount authority).nonce +
      (if authority = included.sender then 1 else 0))
    -- The authorized indicator has a different hash from empty code.
    (ne : keccak256 (delegationIndicator auth.address) ≠ EMPTY_CODE_HASH)
    -- Observe the prepared call and its children without entering a creation.
    (run : observeDelegation authority env block included tx = .ok (out, some t)) :
    -- The ordinary run returns the same output.
    processTransaction env block included tx = .ok out ∧
    -- A failed top-level frame keeps the authorization and its spent nonce.
    (out.error.isSome → HoldsCode authority (delegationIndicator auth.address) out.state ∧
      (out.state.getAccount authority).nonce = auth.nonce + 1) ∧
    -- On success the last surviving update selects the code, or the authorization stands.
    (out.error = none →
      let code := DelegateTrace.code (delegationIndicator auth.address) t.last
      (out.state.getAccount authority).codeHash = keccak256 code ∧
      -- For the bytes, exclude a hash shared with empty code or a different disabled indicator.
      (keccak256 code ≠ EMPTY_CODE_HASH → IndicatorsApartFrom code →
        HoldsCode authority code out.state ∧
        -- After an update the next ordinary transaction cannot come from the authority.
        (t.last.isSome → ∀ (nextEnv : BlockEnvironment fork) (next : Transaction)
            (gas : BlockGas) (inc : Included),
          checkInclusion nextEnv.chainId nextEnv gas (.ofBlock out.block) next = .ok inc →
            inc.sender ≠ authority))) := by
  have post : Result authority auth t out.state out.error := by
    have hg : fork ≥ .glamsterdam :=
      Nat.le_trans (show Fork.glamsterdam ≤ Fork.hegota by decide) hf
    rw [observeDelegation, processTransactionWith, withForkMeter, ite_eq_left hg,
      runTransactionWith] at run
    obtain ⟨target, -, afterTarget⟩ := lifted run
    obtain ⟨bought, buy, afterGas⟩ := lifted afterTarget
    obtain ⟨msg, message, rest⟩ := lifted afterGas
    obtain ⟨⟨output, s⟩, call, afterCall⟩ := stateT_bind_eq_ok rest
    obtain ⟨⟨state, gas⟩, pay, afterPay⟩ := lifted afterCall
    obtain ⟨final, del, endRun⟩ := lifted afterPay
    cases endRun
    have boughtOk := mapError_ok_iff.mp buy
    have guard := checkInclusion_sender_nonce_ne check
    have accepts : authorityAccepts bought authority auth = .ok true := by
      obtain ⟨hash, bump, -⟩ := buyGas_authority guard boughtOk authority
      have code : bought.getAccountCode authority = .ok .empty := by
        rw [TransactionState.getAccountCode, hash, (buyGas_keeps guard boughtOk).2.2]
        exact empty
      simp [authorityAccepts, code, bind, Except.bind, pure, Except.pure, bump, ← nonce]
    rw [list] at call
    -- Only type 4 carries authorizations, and it always has a recipient.
    obtain ⟨recipient, to⟩ : ∃ recipient, tx.to = some recipient := by
      cases h : tx.to with
      | none => rw [authorizations_eq_nil_of_to_eq_none h] at list; cases list
      | some r => exact ⟨r, rfl⟩
    obtain ⟨pos, kept, before⟩ := observedCall call hf
      ((target_transactionMessage message).1.trans to)
      scope signed delegate accepts ne (by rw [pendingCode_buyGas boughtOk]; rfl) rfl
    exact settle (mapError_ok_iff.mp pay) (mapError_ok_iff.mp del) pos kept before
  -- Dropping the trace recovers the production run with the same output.
  have plain := processTransactionWith_modify (fun e => DelegateTrace.record authority e)
    (fun _ _ => some {}) env block included tx some {} none
  unfold observeDelegation at run
  rw [run] at plain
  refine ⟨plain.symm, ?_, ?_⟩
  · intro failed
    cases err : out.error with
    | none => simp [err] at failed
    | some e => rw [err] at post; exact post
  · intro success
    rw [success] at post
    unfold Result at post
    dsimp only at post ⊢
    refine ⟨post.1, fun nonempty apart => ?_⟩
    have stored : HoldsCode authority
        (DelegateTrace.code (delegationIndicator auth.address) t.last) out.state :=
      ⟨post.1, post.2 nonempty apart⟩
    refine ⟨stored, ?_⟩
    intro updated nextEnv next gas inc accepted
    cases last : t.last with
    | none => simp [last] at updated
    | some b =>
      rw [last] at stored
      exact excluded (delegate := b) stored accepted

end EthLib.Execution.Transactions
