module

public import EthLib.Consensus.Proofs.Containers.DepositData
public import EthLib.Consensus.Proofs.DepositContract.Tree
public import Mathlib.Data.List.Forall2
import Mathlib.Data.List.Induction

/-!
# Proofs: the deposits of the deposit contract

The root that the contract computes for a deposit is the SSZ root of its deposit data.

A deposit that succeeds adds that root as a leaf, and emits the fields of the data and its index.

So after any deposits, the deposit root of the contract is the SSZ root of the list of their data.
-/

@[expose] public section

namespace EthLib.Consensus

open Base DepositMerkleTree DepositTree Serialization.Ssz

namespace DepositData

/-- The root that the contract computes from the fields of a deposit data is its SSZ root. -/
theorem hashTreeRoot_eq_contractNode (data : DepositData) :
    SszType.hashTreeRoot data = .ok data.contractNode := by
  have h := hashTreeRootM_depositData (m := Id) Cryptography.Hash.Sha256.hash data
  rw [ofHash_sha256] at h
  rw [SszType.hashTreeRoot_eq]
  have h' : Serialization.Ssz.hashTreeRoot (SszType.desc DepositData) (SszType.toValue data) = _ :=
    h
  rw [h']
  simp only [bind, Except.bind, pure]
  apply toChunk_ok_iff.mpr
  have e1 : ∀ v : Vector UInt8 48, (v.toList ++ List.replicate 16 0).toArray
      = v.toArray ++ Array.replicate 16 0 := by
    intro v; rw [← Vector.toList_toArray]; simp
  have e2 : ∀ v : Vector UInt8 96, (v.toList.take 64).toArray = v.toArray.extract 0 64 := by
    intro v; rw [← Vector.toList_toArray]; apply Array.ext'; simp
  have e3 : ∀ v : Vector UInt8 96, (v.toList.drop 64 ++ List.replicate 32 0).toArray
      = v.toArray.extract 64 96 ++ Array.replicate 32 0 := by
    intro v
    rw [← Vector.toList_toArray]; apply Array.ext'
    have : (v.toArray.toList.drop 64).length = 32 := by simp [v.size_toArray]
    simp [Array.toList_extract, List.take_of_length_le (Nat.le_of_eq this)]
  have e4 : ∀ v : Vector UInt8 8, (v.toList ++ List.replicate 24 0).toArray
      = v.toArray ++ Array.replicate 24 0 := by
    intro v; rw [← Vector.toList_toArray]; simp
  simp only [DepositData.contractNode, DepositContract.depositDataNode, hashPair, combine, combineM,
    Cryptography.Hash.Sha256.hash32, uintBytes, Id.run, e1, e2, e3, e4]
  have cat : ∀ a b : ByteArray, a ++ b = ⟨a.data ++ b.data⟩ := fun a b =>
    ByteArray.ext ByteArray.data_append
  simp only [cat, Array.append_assoc]

end DepositData

namespace DepositContract

/-- A deposit succeeds only for a deposit data whose SSZ root the call gives. -/
theorem exists_of_deposit_eq_ok {contract next : DepositContract} {call : DepositCall}
    {event : DepositEvent}
    -- The deposit succeeds, with the storage `next` and the event `event`.
    (deposited : contract.deposit call = .ok (next, event)) :
    -- Some deposit data is behind the call.
    ∃ data : DepositData,
      -- The key of the call is the bytes of the key of the data.
      call.pubkey = data.pubkey.bytes.toList ∧
      -- The credentials of the call are those of the data.
      call.withdrawalCredentials = data.withdrawalCredentials.toList ∧
      -- The signature of the call is that of the data.
      call.signature = data.signature.toList ∧
      -- The value is the amount of the data in wei.
      call.value = data.amount.toNat * GWEI_TO_WEI ∧
      -- The value is at least one ether.
      MIN_DEPOSIT_WEI ≤ call.value ∧
      -- The root of the call is the SSZ root of the data.
      SszType.hashTreeRoot data = .ok call.depositDataRoot ∧
      -- That root joins the tree, which gives the storage `next`.
      contract.pushLeaf call.depositDataRoot = .ok next ∧
      -- The count grows by one.
      next.depositCount = contract.depositCount + 1 ∧
      -- The event carries the fields of the data, then the index of the new leaf.
      event =
        { pubkey := data.pubkey.bytes
          withdrawalCredentials := data.withdrawalCredentials
          amount := ByteOrder.toLE 8 data.amount.toNat
          signature := data.signature
          index := ByteOrder.toLE 8 contract.depositCount } := by
  simp only [DepositContract.deposit] at deposited
  by_cases pk : call.pubkey.length = 48
  case neg => simp [pk, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at deposited
  by_cases wc : call.withdrawalCredentials.length = 32
  case neg =>
    simp [pk, wc, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at deposited
  by_cases sg : call.signature.length = 96
  case neg =>
    simp [pk, wc, sg, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at deposited
  by_cases low : call.value < MIN_DEPOSIT_WEI
  · simp [pk, wc, sg, low, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at deposited
  by_cases whole : call.value % GWEI_TO_WEI ≠ 0
  · simp [pk, wc, sg, low, whole, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at deposited
  by_cases high : 2 ^ 64 ≤ call.value / GWEI_TO_WEI
  · simp [pk, wc, sg, low, whole, high, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at deposited
  by_cases same : DepositContract.depositDataNode ⟨call.pubkey.toArray, by simpa using pk⟩
      ⟨call.withdrawalCredentials.toArray, by simpa using wc⟩
      (ByteOrder.toLE 8 (call.value / GWEI_TO_WEI)) ⟨call.signature.toArray, by simpa using sg⟩
      = call.depositDataRoot
  case neg =>
    simp [pk, wc, sg, low, whole, high, same, bind, Except.bind, pure, Except.pure, throw,
      throwThe, MonadExceptOf.throw] at deposited
  cases pushed : contract.pushLeaf call.depositDataRoot with
  | error err =>
    simp [pk, wc, sg, low, whole, high, same, pushed, bind, Except.bind, pure,
      Except.pure] at deposited
  | ok next' =>
  simp [pk, wc, sg, low, whole, high, same, pushed, bind, Except.bind, pure,
    Except.pure] at deposited
  obtain ⟨rfl, rfl⟩ := deposited
  have fits : call.value / GWEI_TO_WEI < 2 ^ 64 := by omega
  have amount : (call.value / GWEI_TO_WEI).toUInt64.toNat = call.value / GWEI_TO_WEI :=
    UInt64.toNat_ofNat_of_lt' fits
  have divides : call.value / GWEI_TO_WEI * GWEI_TO_WEI = call.value :=
    Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero (by omega))
  refine ⟨⟨⟨⟨call.pubkey.toArray, by simpa using pk⟩⟩,
    ⟨call.withdrawalCredentials.toArray, by simpa using wc⟩, (call.value / GWEI_TO_WEI).toUInt64,
    ⟨call.signature.toArray, by simpa using sg⟩⟩, by simp, by simp, by simp, ?_, ?_, ?_,
    rfl, (depositCount_of_pushLeaf_eq_ok pushed).2, ?_⟩
  · simpa [amount] using divides.symm
  · omega
  · rw [DepositData.hashTreeRoot_eq_contractNode]
    simpa [DepositData.contractNode, amount] using same
  · simp [amount]

/-- The roots that the contract computes for some deposit data are their SSZ roots. -/
private theorem mapM_hashTreeRoot_eq_map_contractNode (deposits : List DepositData) :
    deposits.mapM SszType.hashTreeRoot = .ok (deposits.map DepositData.contractNode) := by
  induction deposits with
  | nil => rfl
  | cons data rest ih =>
    simp only [List.mapM_cons, DepositData.hashTreeRoot_eq_contractNode, ih, bind, Except.bind,
      pure, Except.pure, List.map_cons]

/--
After the roots of up to `2^32 - 1` deposit data, the contract root is the SSZ root of their list.

The list has the limit of the deposit contract, as in the deposit root of the chain.
-/
theorem exists_foldlM_pushLeaf_hashTreeRoot_eq_getDepositRoot (deposits : Array DepositData)
    (bound : deposits.size ≤ MAX_DEPOSIT_COUNT) :
    ∃ contract, (deposits.toList.map DepositData.contractNode).foldlM
        DepositContract.pushLeaf DepositContract.empty = .ok contract ∧
      contract.depositCount = deposits.size ∧
      SszType.hashTreeRoot (⟨deposits, Nat.le_trans bound (Nat.sub_le _ _)⟩ :
        SszList DepositData DEPOSIT_CONTRACT_LIMIT) = .ok contract.getDepositRoot := by
  have rooted := mapM_hashTreeRoot_eq_map_contractNode deposits.toList
  have count : (deposits.toList.map DepositData.contractNode).length = deposits.size := by simp
  obtain ⟨contract, run, counted, -⟩ := exists_foldlM_pushLeaf_empty_eq_ok _ (count ▸ bound)
  have pushed := pushLeaves_new _ (count ▸ bound)
  obtain ⟨root, getRoot, hroot⟩ := hashTreeRoot_eq_getRoot_pushLeaves deposits
    (Nat.le_trans bound (Nat.sub_le _ _)) _ rooted pushed
  have same := getRoot_eq_getDepositRoot run pushed
  rw [getRoot] at same
  cases same
  exact ⟨contract, run, counted.trans count, hroot⟩

/-- A call with a deposit data of one ether or more and its SSZ root succeeds if there is room. -/
theorem exists_deposit_eq_ok {contract : DepositContract} {call : DepositCall}
    -- The deposit data behind the call.
    (data : DepositData)
    -- The key of the call is the bytes of the key of the data.
    (pubkey : call.pubkey = data.pubkey.bytes.toList)
    -- The credentials of the call are those of the data.
    (credentials : call.withdrawalCredentials = data.withdrawalCredentials.toList)
    -- The signature of the call is that of the data.
    (signature : call.signature = data.signature.toList)
    -- The value is the amount of the data in wei.
    (value : call.value = data.amount.toNat * GWEI_TO_WEI)
    -- The value is at least one ether.
    (enough : MIN_DEPOSIT_WEI ≤ call.value)
    -- The root of the call is the SSZ root of the data.
    (rooted : SszType.hashTreeRoot data = .ok call.depositDataRoot)
    -- The tree has room for one more leaf.
    (room : contract.depositCount < MAX_DEPOSIT_COUNT) :
    -- The root joins the tree, which gives the storage `next`.
    ∃ next, contract.pushLeaf call.depositDataRoot = .ok next ∧
      -- The deposit gives `next` and the fields of the data with the index of the new leaf.
      contract.deposit call = .ok (next,
        { pubkey := data.pubkey.bytes
          withdrawalCredentials := data.withdrawalCredentials
          amount := ByteOrder.toLE 8 data.amount.toNat
          signature := data.signature
          index := ByteOrder.toLE 8 contract.depositCount }) := by
  obtain ⟨next, pushed, -⟩ := exists_pushLeaf_eq_ok contract room call.depositDataRoot
  have pos : 0 < GWEI_TO_WEI := by decide
  have amount : call.value / GWEI_TO_WEI = data.amount.toNat := by
    rw [value]; exact Nat.mul_div_cancel _ pos
  have whole : call.value % GWEI_TO_WEI = 0 := by rw [value]; exact Nat.mul_mod_left _ _
  have fits : ¬2 ^ 64 ≤ data.amount.toNat := by have := data.amount.toNat_lt; omega
  have same : DepositContract.depositDataNode data.pubkey.bytes data.withdrawalCredentials
      (ByteOrder.toLE 8 data.amount.toNat) data.signature = call.depositDataRoot := by
    rw [DepositData.hashTreeRoot_eq_contractNode] at rooted
    exact Except.ok.inj rooted
  have low : ¬call.value < MIN_DEPOSIT_WEI := by omega
  have pk : call.pubkey.length = 48 := by simp [pubkey]
  have wc : call.withdrawalCredentials.length = 32 := by simp [credentials]
  have sg : call.signature.length = 96 := by simp [signature]
  have hp : (⟨call.pubkey.toArray, by simpa using pk⟩ : Vector UInt8 48) = data.pubkey.bytes := by
    apply Vector.toArray_inj.mp
    simp [pubkey, Vector.toList]
  have hw : (⟨call.withdrawalCredentials.toArray, by simpa using wc⟩ : Bytes32)
      = data.withdrawalCredentials := by
    apply Vector.toArray_inj.mp
    simp [credentials, Vector.toList]
  have hs : (⟨call.signature.toArray, by simpa using sg⟩ : Vector UInt8 96) = data.signature := by
    apply Vector.toArray_inj.mp
    simp [signature, Vector.toList]
  refine ⟨next, pushed, ?_⟩
  simp [DepositContract.deposit, pk, wc, sg, amount, low, whole, fits, hp, hw, hs, same,
    pushed, bind, Except.bind, pure, Except.pure]

/-- Calls that succeed from the empty contract push the SSZ roots of the data that they carry. -/
private theorem foldlM_deposit_roots {calls : List DepositCall} {contract : DepositContract}
    -- The calls succeed in order from the empty contract, which gives `contract`.
    (run : calls.foldlM (fun current call => Prod.fst <$> current.deposit call)
      DepositContract.empty = .ok contract) :
    -- Some deposit data are behind the calls.
    ∃ deposits : List DepositData,
      -- Each call carries its data, in order.
      List.Forall₂ DepositCall.Carries calls deposits ∧
      -- The roots of the calls are the SSZ roots of the data.
      deposits.mapM SszType.hashTreeRoot = .ok (calls.map (·.depositDataRoot)) ∧
      -- The count is the number of calls.
      contract.depositCount = calls.length ∧
      -- There are at most `2^32 - 1` calls.
      calls.length ≤ MAX_DEPOSIT_COUNT ∧
      -- The roots of the calls, pushed from the empty contract, give `contract`.
      (calls.map (·.depositDataRoot)).foldlM DepositContract.pushLeaf DepositContract.empty
        = .ok contract := by
  induction calls using List.reverseRecOn generalizing contract with
  | nil =>
    cases run
    exact ⟨[], .nil, rfl, rfl, by simp, rfl⟩
  | append_singleton calls call ih =>
    rw [List.foldlM_append] at run
    cases before : calls.foldlM (fun current call => Prod.fst <$> current.deposit call)
        DepositContract.empty with
    | error err => simp [before, bind, Except.bind] at run
    | ok current =>
    simp only [before, List.foldlM_cons, List.foldlM_nil, bind, Except.bind] at run
    cases deposited : current.deposit call with
    | error err => simp [deposited] at run
    | ok result =>
    obtain ⟨next, event⟩ := result
    simp only [deposited, Functor.map, Except.map, pure, Except.pure] at run
    cases run
    obtain ⟨deposits, related, mapped, count, bound, pushed⟩ := ih before
    obtain ⟨data, pk, wc, sg, value, -, rooted, push, grown, -⟩ := exists_of_deposit_eq_ok deposited
    obtain ⟨room, -⟩ := depositCount_of_pushLeaf_eq_ok push
    refine ⟨deposits ++ [data], ?_, ?_, by simp [grown, count], by simp; omega, ?_⟩
    · exact List.rel_append related (.cons (And.intro pk (And.intro wc (And.intro sg value))) .nil)
    · simp only [List.mapM_append, mapped, List.map_append, List.map_cons, List.map_nil,
        List.mapM_cons, List.mapM_nil, rooted, bind, Except.bind, pure, Except.pure]
    · simp only [List.map_append, List.map_cons, List.map_nil, List.foldlM_append, pushed,
        List.foldlM_cons, List.foldlM_nil, bind, Except.bind, push]
      rfl

/-- From the empty contract each successful call counts once, up to the limit of the tree. -/
theorem depositCount_of_foldlM_deposit {calls : List DepositCall} {contract : DepositContract}
    (run : calls.foldlM (fun current call => Prod.fst <$> current.deposit call)
      DepositContract.empty = .ok contract) :
    contract.depositCount = calls.length ∧ contract.depositCount ≤ MAX_DEPOSIT_COUNT := by
  obtain ⟨_, _, _, count, bound, _⟩ := foldlM_deposit_roots run
  exact ⟨count, count.symm ▸ bound⟩

/-- A deposit succeeds exactly when the call carries a deposit data of at least one ether.

Its root must be the SSZ root of that data, and the tree must have room. -/
theorem deposit_eq_ok_iff {contract : DepositContract} {call : DepositCall} :
    (∃ next event, contract.deposit call = .ok (next, event)) ↔
      ∃ data : DepositData, call.Carries data ∧ MIN_DEPOSIT_WEI ≤ call.value ∧
        SszType.hashTreeRoot data = .ok call.depositDataRoot ∧
        contract.depositCount < MAX_DEPOSIT_COUNT := by
  constructor
  · rintro ⟨next, event, deposited⟩
    obtain ⟨data, pubkey, credentials, signature, value, enough, rooted, pushed, -⟩ :=
      exists_of_deposit_eq_ok deposited
    exact ⟨data, ⟨pubkey, credentials, signature, value⟩, enough, rooted,
      (depositCount_of_pushLeaf_eq_ok pushed).1⟩
  · rintro ⟨data, ⟨pubkey, credentials, signature, value⟩, enough, rooted, room⟩
    obtain ⟨next, -, deposited⟩ :=
      exists_deposit_eq_ok data pubkey credentials signature value enough rooted room
    exact ⟨next, _, deposited⟩

/-- After calls to deposit from the empty contract, its root is the SSZ root of their data. -/
theorem exists_hashTreeRoot_of_foldlM_deposit {calls : List DepositCall}
    {contract : DepositContract}
    -- The calls succeed in order from the empty contract, which gives `contract`.
    (run : calls.foldlM (fun current call => Prod.fst <$> current.deposit call)
      DepositContract.empty = .ok contract) :
    -- Some deposit data are behind the calls.
    ∃ deposits : List DepositData,
      -- Each call carries its data, in order.
      List.Forall₂ DepositCall.Carries calls deposits ∧
      -- The roots of the calls are the SSZ roots of the data.
      deposits.mapM SszType.hashTreeRoot = .ok (calls.map (·.depositDataRoot)) ∧
      -- There are at most `2^32 - 1` of them.
      ∃ fits : deposits.length ≤ MAX_DEPOSIT_COUNT,
        -- The deposit root is the SSZ root of their list, with the limit of the contract.
        SszType.hashTreeRoot (⟨deposits.toArray, by
            rw [List.size_toArray]; exact Nat.le_trans fits (Nat.sub_le _ _)⟩ :
          SszList DepositData DEPOSIT_CONTRACT_LIMIT) = .ok contract.getDepositRoot := by
  obtain ⟨deposits, related, mapped, count, bound, pushed⟩ := foldlM_deposit_roots run
  have size : deposits.length = calls.length := related.length_eq.symm
  have same := mapped
  rw [mapM_hashTreeRoot_eq_map_contractNode] at same
  have roots := Except.ok.inj same
  obtain ⟨contract', run', _, root⟩ := exists_foldlM_pushLeaf_hashTreeRoot_eq_getDepositRoot
    deposits.toArray (by simpa [size] using bound)
  simp only [roots] at run'
  rw [pushed] at run'
  cases run'
  exact ⟨deposits, related, mapped, by simpa [size] using bound, root⟩

end DepositContract

end EthLib.Consensus
