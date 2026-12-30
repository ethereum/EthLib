module

public import EthLib.Execution.Proofs.Evm.Call.Fresh
public import EthLib.Execution.Proofs.Transactions.StorageAt
import EthLib.Execution.Proofs.Transactions.StorageInvariant

/-!
# Proofs: the first frame and settled storage of a direct transaction

A direct call to nonempty code pays no [new account charge][setup].

A [revert or an exceptional halt][gas] restores storage before gas settlement.

Before its code runs, a direct call can emit only a [transfer log][transfer].

[Deletion][deletion] cannot clear a contract that already held code.

[transfer]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7708.md#eth-transfer-logs
[deletion]: https://eips.ethereum.org/EIPS/eip-6780#specification
[setup]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-2780.md#runtime-gas-costs
[gas]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8037.md#gas-accounting-for-halts-and-reverts
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State (Account TransactionState BlockState EMPTY_CODE_HASH)
open EthLib.Execution.State.TransactionState

variable {fork : Fork} {target : Address} {code : ByteArray} {state : TransactionState}

private theorem hash_ne_empty (size : code.size ≠ 0)
    (installed : state.getAccountCode target = .ok code) :
    (state.getAccount target).codeHash ≠ EMPTY_CODE_HASH := by
  intro h
  simp [getAccountCode, getCode, h] at installed
  exact size (congrArg ByteArray.size installed.symm)

/-- A change to a nonce or balance keeps the code and storage of a contract. -/
private theorem contract_modifyState
    -- The code is nonempty.
    (size : code.size ≠ 0)
    -- The account at the target holds it.
    (installed : state.getAccountCode target = .ok code)
    -- The update applies to one account.
    {other : Address} {f : Account → Except State.StateError Account}
    -- The change preserves that account's code hash.
    (keeps : ∀ a b, f a = .ok b → b.codeHash = a.codeHash)
    -- The update succeeds.
    {next : TransactionState} (updated : state.modifyState fork other f = .ok next) :
    -- The same code remains installed.
    next.getAccountCode target = .ok code ∧
    -- Every storage key still reads the same.
    next.getStorage target = state.getStorage target := by
  obtain ⟨a, ha, self, rest⟩ := modifyState_eq_ok updated
  have hash : (next.getAccount target).codeHash = (state.getAccount target).codeHash := by
    by_cases eq : target = other
    · rw [eq, self, keeps _ _ ha]
    · rw [rest _ eq]
  constructor
  · rw [getAccountCode, hash, getCode_modifyState updated]
    exact installed
  funext key
  rw [getStorage_modifyState updated, ite_eq_right]
  rintro ⟨rfl, absent⟩
  apply hash_ne_empty size installed
  rw [← hash]
  simp [getAccount, absent, State.EMPTY_ACCOUNT]

/-- A balance credit preserves the code and storage of every contract, even the recipient. -/
theorem contract_createEther {next : TransactionState} {recipient : Address} {amount : U256}
    (size : code.size ≠ 0) (installed : state.getAccountCode target = .ok code)
    (credit : state.createEther fork recipient amount = .ok next) :
    next.getAccountCode target = .ok code ∧ next.getStorage target = state.getStorage target :=
  contract_modifyState size installed (fun _ _ h => by rw [Account.credit_frame h]) credit

/-- A call that selects bytecode reaches its frame after the optional transfer of value. -/
private theorem frame_of_message
    -- Take a message, a substate and a state gas meter.
    {msg : Message fork} {ss : Substate} {meter : StateGasMeter}
    -- The meter holds at most the gas of the message.
    {held : GasMeter.gasHeld meter ≤ msg.gas} {ended}
    -- The recipient is outside the precompiles.
    (plain : precompileAddress fork msg = none)
    -- The message returns a frame, possibly after rollback.
    (run : processMessage fork msg state ss meter held = .ok ended) :
    -- Entry includes the value transfer and its logs.
    ∃ entry sub stopped, Entered fork msg state ss entry sub ∧
      -- The interpreter runs this frame.
      runFrame (step fork) (step_decreases fork) msg.gas (processRunner fork msg.gas)
        (startFrame msg entry sub meter) held = .ok stopped ∧
      -- A failed frame rolls back to the state before the transfer.
      ended.val = rollbackOnError state stopped := by
  rw [processMessage_unfold] at run
  obtain ⟨last, body, rolled⟩ := map_ok_iff.mp run
  have eq := congrArg Subtype.val rolled
  simp only [plain] at body
  split at body <;> rename_i move
  all_goals
    obtain ⟨entry, paid, body⟩ := bind_ok_iff.mp body
    split at body
    · cases body
    rename_i stopped ran
    cases body
    refine ⟨entry, _, stopped, ?_, ran, eq.symm⟩
  · exact .inr ⟨move, mapError_ok_iff.mp paid, by rw [ite_eq_left move]⟩
  · cases paid
    exact .inl ⟨move, rfl, by rw [ite_eq_right move]⟩

/-- An installed contract needs neither a new account nor a delegate access. -/
private theorem prepare_direct_call
    -- Take the message, substate, chain ID and accounts whose first write is paid.
    {msg : Message fork} {ss : Substate} {chainId : Nat} {paid : Std.ExtTreeSet Address}
    -- The message calls the recipient.
    (to : msg.target = some target)
    -- The code is nonempty.
    (size : code.size ≠ 0)
    -- The target holds that code.
    (installed : state.getAccountCode target = .ok code)
    -- The code names no delegate.
    (direct : delegatedAddress code = none) :
    -- The preparation succeeds with this contract's code and the full initial meter.
    ∃ read, prepareFirstFrame (Meter := StateGasMeter) chainId msg state ss [] paid =
        .ok (.ofMeter { msg with code } read ss 0 (StateGasMeter.start msg.gas msg.reservoir)) ∧
      -- Recording reads preserves the code, storage and set of created accounts.
      (∀ a, read.getAccountCode a = state.getAccountCode a) ∧
      read.getStorage = state.getStorage ∧
      read.createdAccounts = state.createdAccounts := by
  let meter := StateGasMeter.start msg.gas msg.reservoir
  let read := if msg.value ≠ 0 then state.recordAccountRead target else state
  have alive : read.isAccountAlive target ≠ false := by
    intro dead
    have empty := isAccountAlive_eq_false_iff_getAccount_eq_empty.mp dead
    have eq : read.getAccount target = state.getAccount target := by unfold read; split <;> rfl
    exact hash_ne_empty size installed (congrArg Account.codeHash (eq.symm.trans empty))
  have codeOk : read.getAccountCode target = .ok code := by
    unfold read
    split <;> exact installed
  refine ⟨read.recordAccountRead target, ?_, ?_⟩
  · exact prepareFirstFrame_call_eq_result (target := target)
      { targetOk := to
        done := { state, accessed := ss.accessedAddresses, refund := 0, meter,
                  paidWrites := paid, delegated := ∅ }
        doneOk := rfl
        read, readOk := rfl
        meter, meterOk := by simp [alive]; rfl
        code, codeOk
        delegate := none
        delegateOk := by simp [delegateOf, direct]
        charged := meter
        chargedOk := nofun
        delegateCode := code
        delegateCodeOk := nofun }
  · unfold read
    split <;> exact ⟨fun _ => rfl, rfl, rfl⟩

/-- A transfer changes neither the installed code nor its storage, even for a self-transfer. -/
private theorem contract_entered
    -- Take the message and the states at entry.
    {msg : Message fork} {ss sub : Substate} {entry : TransactionState}
    -- From Paris, entry does not create an absent target.
    (active : .paris ≤ fork)
    -- The code is nonempty.
    (size : code.size ≠ 0)
    -- The target holds that code.
    (installed : state.getAccountCode target = .ok code)
    -- The message has entered the frame.
    (enter : Entered fork msg state ss entry sub) :
    -- The code remains installed.
    entry.getAccountCode target = .ok code ∧
    -- The contract has the same storage at entry.
    entry.getStorage target = state.getStorage target := by
  have start : startState fork msg state = state := ite_eq_right (Nat.not_lt.mpr active)
  rcases enter with ⟨-, rfl, -⟩ | ⟨-, move, -⟩
  · rw [start]
    exact ⟨installed, rfl⟩
  rw [start, moveEther] at move
  obtain ⟨mid, debit, credit⟩ := bind_ok_iff.mp move
  obtain ⟨code1, storage1⟩ := contract_modifyState size installed
    (fun _ _ h => by rw [Account.debit_frame h]) debit
  obtain ⟨code2, storage2⟩ := contract_createEther size code1 credit
  exact ⟨code2, storage2.trans storage1⟩

variable {env : BlockEnvironment fork} {block : BlockState} {included : Included}
  {tx : Transaction} {out : TransactionOutput}

/-- The state and substate at entry to the transaction's first frame, after any value transfer. -/
def DirectEntry (env : BlockEnvironment fork) (block : BlockState) (included : Included)
    (tx : Transaction) (msg : Message fork) (entry : TransactionState) (sub : Substate) : Prop :=
  let gas := allocateGas fork tx included.intrinsicGas
  let sender := included.sender
  let target := msg.currentTarget
  tx.to = some target ∧ tx.authorizations = [] ∧
  ∃ (bought : TransactionState) (initial : Message fork) (first : FirstFrame fork StateGasMeter),
    -- The sender buys gas before the message runs.
    buyGas env (.ofBlock block) sender tx = .ok bought ∧
    -- The message uses the ordinary precompile addresses.
    transactionMessage env
      { origin := sender, gasPrice := included.gasPrice,
        blobVersionedHashes := fun _ => tx.blobHashes }
      sender target gas.execution tx = .ok initial ∧
    -- The first frame receives the reservoir and the transaction's initial accesses.
    prepareFirstFrame env.chainId.toNat { initial with reservoir := gas.reservoir } bought
      (startSubstate fork env.coinbase sender target tx) tx.authorizations
      (paidWrites sender target tx) = .ok first ∧
    -- Entry includes the transfer and its logs, if any.
    first.message = msg ∧ first.meter = StateGasMeter.start msg.gas msg.reservoir ∧
    Entered fork msg first.state first.substate entry sub

/-- The code and storage of each nonempty contract at entry and after settlement. -/
def ContractStates (block : BlockState) (entry : TransactionState)
    (stopped : Evm fork StateGasMeter) (out : TransactionOutput) : Prop :=
  ∀ {a : Address} {bytes : ByteArray}, bytes.size ≠ 0 →
    (TransactionState.ofBlock block).getAccountCode a = .ok bytes →
    -- Gas purchase and value transfer affect neither code nor storage.
    entry.getAccountCode a = .ok bytes ∧
    entry.getStorage a = (TransactionState.ofBlock block).getStorage a ∧
    -- A failed frame loses its writes before settlement.
    out.state.getStorage a =
      (if stopped.error.isSome then (TransactionState.ofBlock block).getStorage a
       else stopped.state.getStorage a) ∧
    -- Code kept by the frame survives settlement and deletion.
    (stopped.state.getAccountCode a = .ok bytes → out.state.getAccountCode a = .ok bytes)

/-- A direct transaction links its first frame to every contract present at the start. -/
theorem exists_directFrame_of_processTransaction
    -- The transaction uses the state gas meter.
    (active : .glamsterdam ≤ fork)
    -- The transaction calls the recipient.
    (to : tx.to = some target)
    -- No authorization can change its code.
    (auths : tx.authorizations = [])
    -- The recipient holds the given code before the purchase of gas.
    (installed : (TransactionState.ofBlock block).getAccountCode target = .ok code)
    -- The code is nonempty.
    (size : code.size ≠ 0)
    -- The code names no delegate.
    (direct : delegatedAddress code = none)
    -- No fork places a precompile at the recipient.
    (plain : Precompiles.addedAt target.toU256.toNat = none)
    -- The transaction returns an output under the ordinary rules.
    (run : processTransaction env block included tx = .ok out) :
    -- The top-level call runs the installed code at the recipient.
    ∃ (msg : Message fork) (entry : TransactionState) (sub : Substate)
        (stopped : Evm fork StateGasMeter),
      -- The frame starts after the gas purchase, the first message and any value transfer.
      DirectEntry env block included tx msg entry sub ∧
      -- The message runs the code at the recipient at depth zero.
      msg.depth = 0 ∧
      msg.currentTarget = target ∧
      msg.code = code ∧
      -- The frame can write and receives the sender, data and value of the transaction.
      msg.isStatic = false ∧
      msg.caller = included.sender ∧
      msg.calldata = tx.data ∧
      msg.value = tx.value ∧
      -- The allocation supplies both gas pools.
      msg.gas = (allocateGas fork tx included.intrinsicGas).execution ∧
      msg.reservoir = (allocateGas fork tx included.intrinsicGas).reservoir ∧
      -- Execution starts at that entry and ends at the frame before rollback.
      runFrame (step fork) (step_decreases fork) msg.gas (processRunner fork msg.gas)
        (startFrame msg entry sub (StateGasMeter.start msg.gas msg.reservoir))
        (Nat.le_refl _) = .ok stopped ∧
      -- Settlement reports the frame's error.
      out.error = stopped.error ∧
      -- Each entry log holds a single transfer amount.
      (∀ log ∈ sub.logs.toList, log.data.size = 32) ∧
      -- A failed frame loses its logs.
      out.logs = (if stopped.error.isSome then #[] else stopped.substate.logs) ∧
      -- Every contract sees the initial storage and keeps its settled writes on success.
      ContractStates block entry stopped out := by
  rw [processTransaction_of_glamsterdam active] at run
  obtain ⟨recipient, bought, msg, output, settled, used, final, dest, buy, message, call,
    settle, delete, rfl⟩ := runTransaction_eq_ok_iff.mp run
  rw [messageTarget, to] at dest
  cases dest
  -- Keep the original message equation to identify the entry after loading the code.
  have initial := message
  rw [transactionMessage_eq, to] at message
  generalize hmsg : { msg with reservoir :=
    (allocateGas fork tx included.intrinsicGas).reservoir } = sent at call
  cases message
  rw [auths] at call
  -- Buying gas changes the sender's nonce and balance.
  obtain ⟨mid, nonce, fee⟩ := bind_ok_iff.mp buy
  have boughtAt {a : Address} {bytes : ByteArray} (nonempty : bytes.size ≠ 0)
      (codeAt : (ofBlock block).getAccountCode a = .ok bytes) :
      bought.getAccountCode a = .ok bytes ∧ bought.getStorage a = (ofBlock block).getStorage a := by
    obtain ⟨midCode, slots⟩ := contract_modifyState nonempty codeAt
      (fun _ _ h => by cases h; rfl) nonce
    obtain ⟨loaded, same⟩ := contract_modifyState nonempty midCode
      (fun _ _ h => by split at h <;> cases h; rfl) fee
    exact ⟨loaded, same.trans slots⟩
  have fresh (a : Address) : a ∉ bought.createdAccounts := by
    rw [createdAccounts_modifyState fee, createdAccounts_modifyState nonce]
    simp [ofBlock]
  -- Under EIP-6780, deletion can clear only accounts created by this transaction.
  have outside := sameOutside_deleteAccounts_of_dencun (Nat.le_trans (by decide) active)
    call settle delete
  have created := createdAccounts_settleGas settle
  -- The transaction calls its recipient with the ordinary precompile addresses.
  have to' : sent.target = some target := by subst sent; rfl
  have pre : precompileAddress fork sent = none := by
    subst sent
    simp [precompileAddress, Precompiles.isPrecompile, plain]
  rw [processMessageCall_unfold] at call
  obtain ⟨read, prepared, codes, slots, same⟩ := prepare_direct_call
    (chainId := env.chainId.toNat)
    (ss := startSubstate fork env.coinbase included.sender target tx)
    (paid := paidWrites included.sender target tx) to' size (boughtAt size installed).1 direct
  rw [to', prepared] at call
  obtain ⟨ended, executed, result⟩ := bind_ok_iff.mp call
  cases result
  have fr := createsFresh_processMessage executed
  rw [state_ofFrame] at created settle
  obtain ⟨entry, sub, stopped, enter, ran, rolled⟩ :=
    frame_of_message (msg := { sent with code }) pre executed
  have entryOk : DirectEntry env block included tx { sent with code } entry sub := by
    subst sent
    rw [← auths] at prepared
    exact ⟨to, auths, bought, _, _, buy, initial, prepared, rfl, rfl, enter⟩
  refine ⟨{ sent with code }, entry, sub, stopped, entryOk, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_,
    ran, ?_, ?_, ?_, ?_⟩
  all_goals try subst sent; rfl
  · dsimp only
    rw [error_ofFrame, rolled]
    unfold rollbackOnError
    split <;> rfl
  · change Entered fork { sent with code } read
      (startSubstate fork env.coinbase included.sender target tx) entry sub at enter
    rcases enter with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · simp [startSubstate, Substate.empty]
    · simp only [startSubstate, Substate.empty, pushTransferLog]
      split
      · simp only [Array.toList_push, List.nil_append, List.mem_singleton]
        rintro log rfl
        rfl
      · simp
  · dsimp only
    rw [rolled]
    unfold rollbackOnError
    split <;> simp [CallOutput.ofFrame, *]
  · intro a bytes nonempty codeAt
    obtain ⟨boughtCode, boughtSlots⟩ := boughtAt nonempty codeAt
    have loaded := (codes a).trans boughtCode
    have original := (congrFun slots a).trans boughtSlots
    obtain ⟨atEntry, entrySlots⟩ := contract_entered (Nat.le_trans (by decide) active)
      nonempty loaded enter
    -- The contract already had code, so deletion cannot reach it.
    have hash := hash_ne_empty nonempty loaded
    have survives : a ∉ settled.createdAccounts.toList := by
      rw [Std.ExtTreeSet.mem_toList, created]
      intro mem
      exact hash ((fr.fresh a mem (same ▸ fresh a)).resolve_right id).2
    have keeps := keptOrWipedEmpty_settleGas (address := a) settle
    have storage := keeps.1.resolve_right (fun h => hash (fr.kept a id h.2.2.1))
    refine ⟨atEntry, entrySlots.trans original, ?_, ?_⟩
    · change final.getStorage a = _
      rw [funext (outside a survives).2.1, storage]
      split
      · rename_i failed
        have err : ended.val.error.isSome = true := by
          rw [rolled, rollbackOnError, ite_eq_left failed]
          exact failed
        exact (funext (getStorage_processMessage_of_error executed err a)).trans original
      · rename_i ok
        rw [rolled, rollbackOnError, ite_eq_right ok]
    · intro kept
      -- Rollback restores the code even if the frame changed it.
      have endedCode : ended.val.state.getAccountCode a = .ok bytes := by
        by_cases failed : stopped.error.isSome
        · have err : ended.val.error.isSome = true := by
            rw [rolled, rollbackOnError, ite_eq_left failed]
            exact failed
          have reads := processMessage_reads_of_error executed err
          rw [getAccountCode, reads.1.getAccount_eq List.not_mem_nil, reads.2]
          exact loaded
        rw [rolled, rollbackOnError, ite_eq_right failed]
        exact kept
      -- Both payments credit balances, even when the beneficiary is this contract.
      obtain ⟨refunded, refund, tip, _⟩ := settleGas_eq_ok_iff.mp settle
      rw [payBeneficiary_of_paris (Nat.le_trans (by decide) active)] at tip
      have paid := (contract_createEther nonempty endedCode (creditEther_eq_ok refund).2).1
      change final.getAccountCode a = _
      rw [getAccountCode, outside.getAccount_eq survives, getCode_deleteAccounts delete]
      exact (contract_createEther nonempty paid (creditEther_eq_ok tip).2).1

/-- A direct transaction runs the recipient's code and settles from its result. -/
theorem exists_runFrame_of_processTransaction
    -- The transaction uses the state gas meter.
    (active : .glamsterdam ≤ fork)
    -- The transaction calls the recipient.
    (to : tx.to = some target)
    -- No authorization can change its code.
    (auths : tx.authorizations = [])
    -- The recipient holds the given code before the purchase of gas.
    (installed : (TransactionState.ofBlock block).getAccountCode target = .ok code)
    -- The code is nonempty.
    (size : code.size ≠ 0)
    -- The code names no delegate.
    (direct : delegatedAddress code = none)
    -- No fork places a precompile at the recipient.
    (plain : Precompiles.addedAt target.toU256.toNat = none)
    -- The transaction returns an output under the ordinary rules.
    (run : processTransaction env block included tx = .ok out) :
    -- The top-level call runs the installed code at the recipient.
    ∃ (msg : Message fork) (entry : TransactionState) (sub : Substate)
        (stopped : Evm fork StateGasMeter),
      -- The frame starts after the gas purchase, the first message and any value transfer.
      DirectEntry env block included tx msg entry sub ∧
      -- The message runs the code at the recipient at depth zero.
      msg.depth = 0 ∧
      msg.currentTarget = target ∧
      msg.code = code ∧
      -- The frame can write and receives the sender, data and value of the transaction.
      msg.isStatic = false ∧
      msg.caller = included.sender ∧
      msg.calldata = tx.data ∧
      msg.value = tx.value ∧
      -- The allocation supplies both gas pools.
      msg.gas = (allocateGas fork tx included.intrinsicGas).execution ∧
      msg.reservoir = (allocateGas fork tx included.intrinsicGas).reservoir ∧
      -- The code and storage survive the gas purchase and transfer.
      entry.getAccountCode target = .ok code ∧
      entry.getStorage target = (TransactionState.ofBlock block).getStorage target ∧
      -- Execution starts at that entry and ends at the frame before rollback.
      runFrame (step fork) (step_decreases fork) msg.gas (processRunner fork msg.gas)
        (startFrame msg entry sub (StateGasMeter.start msg.gas msg.reservoir))
        (Nat.le_refl _) = .ok stopped ∧
      -- Settlement reports the frame's error.
      out.error = stopped.error ∧
      -- It keeps the writes on success and restores the original storage on failure.
      out.state.getStorage target =
        if stopped.error.isSome then (TransactionState.ofBlock block).getStorage target
        else stopped.state.getStorage target := by
  obtain ⟨msg, entry, sub, stopped, enter, depth, recipient, loaded, writable, sender, data,
    value, gas, reservoir, ran, err, _, _, contracts⟩ :=
    exists_directFrame_of_processTransaction active to auths installed size direct plain run
  obtain ⟨atEntry, before, after, _⟩ := contracts size installed
  exact ⟨msg, entry, sub, stopped, enter, depth, recipient, loaded, writable, sender, data,
    value, gas, reservoir, atEntry, before, ran, err, after⟩

end EthLib.Execution.Transactions
