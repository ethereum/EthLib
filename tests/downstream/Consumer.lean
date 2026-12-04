module

public import EthLib.Base.Proofs.Hex
public import EthLib.Cryptography.Bls.Fp12
public import EthLib.Cryptography.Hash.Keccak
public import EthLib.Cryptography.Proofs.HashSig.Interchange
public import EthLib.Cryptography.Proofs.Sphincs.Digest
public import EthLib.Cryptography.Proofs.Sphincs.Fors
public import EthLib.Cryptography.Proofs.Sphincs.Ots
public import EthLib.Cryptography.Proofs.Sphincs.Tree
public import EthLib.Cryptography.Proofs.Sphincs.TweakableHash
public import EthLib.Cryptography.Proofs.Sphincs.Verify
public import EthLib.Execution.Proofs.Transactions.Envelope
public import EthLib.Networking.Proofs.Quic.Frame
public import EthLib.Networking.Proofs.Quic.Packet
public import EthLib.Networking.Proofs.Quic.Tls.Messages
public import EthLib.Networking.Proofs.Quic.Varint
public import EthLib.Serialization.Proofs.Exports.Ssz
public import EthLib.Serialization.Proofs.Rlp
public import EthLib.Serialization.Proofs.Ssz.Typed.Root

/-!
# A downstream consumer of EthLib

A package that depends on EthLib imports these modules and relies on what this file states.

Each example states one declaration that downstream proofs use, with its type written out.

An example that unfolds a definition pins its exposed body.

When an example fails, the public surface of EthLib changed: keep it, or mark the change breaking.
-/

open EthLib

-- A proof that a Keccak-256 circuit or program is right compares its output with this function.
example : (Cryptography.Hash.Keccak.keccak256 : ByteArray → Vector UInt8 32) =
    Cryptography.Hash.Keccak.keccak256 := rfl

-- A proof about a multiplication in Fp12 unfolds the product, so its body stays exposed.
example (a b : Cryptography.Bls.Fp12) :
    Cryptography.Bls.Fp12.mul a b =
      ⟨a.c0 * b.c0 + (a.c1 * b.c1).mulByV,
        (a.c0 + a.c1) * (b.c0 + b.c1) - a.c0 * b.c0 - a.c1 * b.c1⟩ := by
  unfold Cryptography.Bls.Fp12.mul
  rfl

-- A proof that its own RLP decoder is right reads back each encoding through this theorem.
example (x : Serialization.Rlp.Item) (b : ByteArray) (h : Serialization.Rlp.encode x = .ok b) :
    Serialization.Rlp.decode b = .ok x :=
  Serialization.Rlp.decode_encode x b h

-- A proof about an SSZ root of a typed value reduces it to the root of the untyped value.
example {α : Type} [Serialization.Ssz.SszType α] [Serialization.Ssz.LawfulSszType α] {a : α}
    {root : Vector UInt8 32} :
    Serialization.Ssz.SszType.hashTreeRoot a = .ok root ↔
      Serialization.Ssz.hashTreeRoot (Serialization.Ssz.SszType.desc α)
        (Serialization.Ssz.SszType.toValue a) = .ok ⟨root.toArray⟩ :=
  Serialization.Ssz.SszType.hashTreeRoot_ok_iff

-- An SSZ export consumer relates the writer's result to its JSON reference.
example (value : Serialization.Ssz.Value) :
    Serialization.Ssz.Exports.pyOfValue value =
      Exports.PyValue.ofJson (Serialization.Ssz.Exports.Proofs.jsonOfValue value) :=
  Serialization.Ssz.Exports.Proofs.pyOfValue_eq_json value

-- A transaction decoder is checked against the specification through this equivalence.
example (fork : Base.Fork) (bytes : ByteArray) (t : Execution.Transactions.Transaction) :
    Execution.Transactions.decodeTransaction fork bytes = .ok t ↔
      Execution.Transactions.encodeTransaction t = .ok bytes ∧ t.fork ≤ fork :=
  Execution.Transactions.decodeTransaction_eq_ok_iff fork bytes t

-- A proof that its own hex encoder is right reads its output back through this theorem.
example (bytes : List UInt8) :
    Base.hexBytes? (bytes.flatMap Base.byteHexDigits) = some ⟨bytes.toArray⟩ :=
  Base.hexBytes?_flatMap bytes

-- A QUIC integer consumer recovers the value and packed bytes after its encoding.
example (value : Networking.Quic.Varint) (rest : ByteArray) :
    Networking.Quic.Varint.decode (Networking.Quic.Varint.encode value ++ rest) =
      .ok (value, rest) :=
  Networking.Quic.Varint.decode_encode value rest

-- A packet consumer retains the packed payload after a valid encoded header.
example (header : Networking.Quic.Packet.Header) (encoded rest : ByteArray)
    (valid : header.Valid) (written : Networking.Quic.Packet.encode header = .ok encoded)
    (follows : Networking.Quic.Packet.permitsFollowing header rest) :
    Networking.Quic.Packet.decode (Networking.Quic.Packet.shortConnectionIdLength header)
      (encoded ++ rest) = .ok (header, rest) :=
  Networking.Quic.Packet.decode_encode header encoded rest valid written follows

-- A frame consumer preserves packed trailing bytes when the frame permits them.
example (frame : Networking.Quic.Frame.Frame) (packet : Networking.Quic.Packet.PacketType)
    (encoded rest : ByteArray) (written : Networking.Quic.Frame.encode frame = .ok encoded)
    (allowed : frame.allowed packet = true)
    (follows : Networking.Quic.Frame.permitsFollowing frame rest) :
    Networking.Quic.Frame.decode packet (encoded ++ rest) = .ok (frame, rest) :=
  Networking.Quic.Frame.decode_encode frame packet encoded rest written allowed follows

-- A TLS consumer reads back a packed message without consuming its packed trailing bytes.
example (hashLength : Nat) (message : Networking.Quic.Tls.Message) (encoded rest : ByteArray)
    (written : Networking.Quic.Tls.encode hashLength message = .ok encoded) :
    Networking.Quic.Tls.decode hashLength (encoded ++ rest) = .ok (message, rest) :=
  Networking.Quic.Tls.decode_encode written rest

-- A TLS consumer characterizes accepted packed input by its encoded prefix and exact suffix.
example (hashLength : Nat) (message : Networking.Quic.Tls.Message) (input rest : ByteArray) :
    Networking.Quic.Tls.decode hashLength input = .ok (message, rest) ↔
      ∃ encoded, Networking.Quic.Tls.encode hashLength message = .ok encoded ∧
        input = encoded ++ rest :=
  Networking.Quic.Tls.decode_eq_ok_iff

-- A Merkle circuit climbs one level at a time, the held node's side given by a bit of its index.
example {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type}
    (hash : Cryptography.Merkle.Position → α → α → m α) (j : Nat) (path : Nat → α) (n : Nat)
    (value : α) :
    Cryptography.Merkle.climb hash ⟨0, j⟩ value
        (List.ofFn fun level : Fin (n + 1) => path level.val) = (do
      let current ← Cryptography.Merkle.climb hash ⟨0, j⟩ value
        (List.ofFn fun level : Fin n => path level.val)
      if j.testBit n then hash ⟨n + 1, j / 2 ^ (n + 1)⟩ (path n) current
      else hash ⟨n + 1, j / 2 ^ (n + 1)⟩ current (path n)) :=
  Cryptography.Merkle.climb_ofFn_succ hash j path n value

-- A leanSPHINCS circuit hashes every call as the first 16 bytes of the hash of its input.
example (f : ByteArray → Vector UInt8 32) (pkSeed : Cryptography.Sphincs.PkSeed)
    (adrs : Cryptography.Sphincs.Adrs) (payload : ByteArray) :
    (Cryptography.Sphincs.th (Cryptography.Sphincs.pureHash f) pkSeed adrs payload).run
      = Cryptography.Sphincs.trunc Cryptography.Sphincs.Constants.N
          (f (Cryptography.Sphincs.thInput pkSeed adrs payload)) :=
  Cryptography.Sphincs.th_run f pkSeed adrs payload

-- A leanSPHINCS circuit lays out `PK.seed | ADRS | M` as 16 bytes, 32 bytes, then `M`.
example (pkSeed : Cryptography.Sphincs.PkSeed) (adrs : Cryptography.Sphincs.Adrs)
    (payload : ByteArray) :
    (Cryptography.Sphincs.thInput pkSeed adrs payload).data.toList
      = pkSeed.toList ++ adrs.toList ++ payload.data.toList :=
  Cryptography.Sphincs.toList_data_thInput pkSeed adrs payload

-- A leanSPHINCS circuit reads the digest as the first 34 bytes of two hashes of 84 bytes.
example (f : ByteArray → Vector UInt8 32) (rho : Cryptography.Sphincs.Randomizer)
    (pkSeed : Cryptography.Sphincs.PkSeed) (pkRoot : Cryptography.Sphincs.Digest)
    (msg : Cryptography.Sphincs.Message) :
    (Cryptography.Sphincs.hMsg (Cryptography.Sphincs.pureHash f) rho pkSeed pkRoot msg).run
      = Cryptography.Sphincs.trunc Cryptography.Sphincs.Constants.DIGEST_BYTES
          (Vector.ofFn fun i : Fin Cryptography.Sphincs.Constants.DIGEST_CALLS =>
            f (Cryptography.Sphincs.hMsgInput rho pkSeed pkRoot msg i.val)).flatten :=
  Cryptography.Sphincs.hMsg_run f rho pkSeed pkRoot msg

-- A leanSPHINCS circuit hashes a chain step's value at the step's address.
example {m : Type → Type} [Monad m] (H : ByteArray → m (Vector UInt8 32))
    (pkSeed : Cryptography.Sphincs.PkSeed) (key : Cryptography.Sphincs.OtsKey)
    (i : Fin Cryptography.Sphincs.Constants.V)
    (mu : Fin (Cryptography.Sphincs.Constants.CHAIN_LENGTH - 1))
    (value : Cryptography.Sphincs.Digest) :
    Cryptography.Sphincs.chainStep H pkSeed key i mu value
      = Cryptography.Sphincs.th H pkSeed (Cryptography.Sphincs.adrsChain key i mu)
          (EthLib.Base.packBytes value) :=
  Cryptography.Sphincs.chainStep_eq_th H pkSeed key i mu value

-- A leanSPHINCS circuit folds a path as the Merkle climb over the path's entries.
example {m : Type → Type} [Monad m] (H : ByteArray → m (Vector UInt8 32))
    (pkSeed : Cryptography.Sphincs.PkSeed) (layer : Cryptography.Sphincs.Layer) (tree e : Nat)
    (leaf : Cryptography.Sphincs.Digest)
    (pi : Vector Cryptography.Sphincs.Digest layer.height) :
    Cryptography.Sphincs.fold H pkSeed layer tree e leaf pi
      = Cryptography.Merkle.climb (Cryptography.Sphincs.nodeHash H pkSeed layer tree) ⟨0, e⟩ leaf
          pi.toList :=
  Cryptography.Sphincs.fold_eq_climb H e leaf pi

-- A leanSPHINCS circuit that reaches a layer's root has encoded a codeword and climbed to the root.
example (f : ByteArray → Vector UInt8 32) (pkSeed : Cryptography.Sphincs.PkSeed)
    (layer : Cryptography.Sphincs.Layer) (idx : Nat) (msg : Cryptography.Sphincs.Digest)
    (sig : Cryptography.Sphincs.LayerSignature layer) (root : Cryptography.Sphincs.Digest) :
    (Cryptography.Sphincs.layerRoot (Cryptography.Sphincs.pureHash f) pkSeed layer idx msg
        sig).run = some root ↔
      ∃ x, (Cryptography.Sphincs.encode (Cryptography.Sphincs.pureHash f) pkSeed
          (Cryptography.Sphincs.OtsKey.ofIndex layer idx) msg sig.counter).run = some x ∧
        (Cryptography.Sphincs.fold (Cryptography.Sphincs.pureHash f) pkSeed layer
          (Cryptography.Sphincs.OtsKey.ofIndex layer idx).tree
          (Cryptography.Sphincs.OtsKey.ofIndex layer idx).leaf
          (Cryptography.Sphincs.otsLeafHash (Cryptography.Sphincs.pureHash f) pkSeed
            (Cryptography.Sphincs.OtsKey.ofIndex layer idx)
            (Vector.ofFn (Cryptography.Sphincs.chainEnd f pkSeed
              (Cryptography.Sphincs.OtsKey.ofIndex layer idx) x sig.chainValues))).run
          sig.path).run = root :=
  Cryptography.Sphincs.layerRoot_eq_some_iff

-- A leanSPHINCS circuit proves the deployed verifier through the one over a hash, at Keccak-256.
example (pk : Cryptography.Sphincs.PublicKey) (m : Cryptography.Sphincs.Message)
    (sig : Cryptography.Sphincs.Signature) :
    Cryptography.Sphincs.verify pk m sig
      = (Cryptography.Sphincs.verifyWith Cryptography.Sphincs.hashId pk m sig).run :=
  Cryptography.Sphincs.verify_eq_verifyWith pk m sig

-- A leanSPHINCS circuit rejects a layer exactly when its counter does not encode the message.
example (f : ByteArray → Vector UInt8 32) (pkSeed : Cryptography.Sphincs.PkSeed)
    (layer : Cryptography.Sphincs.Layer) (idx : Nat) (msg : Cryptography.Sphincs.Digest)
    (sig : Cryptography.Sphincs.LayerSignature layer) :
    (Cryptography.Sphincs.layerRoot (Cryptography.Sphincs.pureHash f) pkSeed layer idx msg
        sig).run = none ↔
      (Cryptography.Sphincs.encode (Cryptography.Sphincs.pureHash f) pkSeed
        (Cryptography.Sphincs.OtsKey.ofIndex layer idx) msg sig.counter).run = none :=
  Cryptography.Sphincs.layerRoot_eq_none_iff

-- A leanSPHINCS circuit takes the FORS key from the root it recovered for each tree.
example (f : ByteArray → Vector UInt8 32) (pkSeed : Cryptography.Sphincs.PkSeed) (idx : Nat)
    (leaves : Vector (Fin (2 ^ Cryptography.Sphincs.Constants.FORS_HEIGHT))
      Cryptography.Sphincs.Constants.FORS_TREES)
    (openings : Vector Cryptography.Sphincs.TreeOpening Cryptography.Sphincs.Constants.FORS_TREES)
    (roots : Vector Cryptography.Sphincs.Digest Cryptography.Sphincs.Constants.FORS_TREES)
    (hroots : ∀ kappa : Fin Cryptography.Sphincs.Constants.FORS_TREES,
      (Cryptography.Sphincs.treeRecover (Cryptography.Sphincs.pureHash f) pkSeed idx kappa
        leaves[kappa] openings[kappa]).run = roots[kappa]) :
    (Cryptography.Sphincs.forsRecover (Cryptography.Sphincs.pureHash f) pkSeed idx leaves
        openings).run
      = (Cryptography.Sphincs.forsPkFromRoots (Cryptography.Sphincs.pureHash f) pkSeed idx
          roots).run :=
  Cryptography.Sphincs.forsRecover_eq hroots

-- A leanSPHINCS circuit accepts when the three layers, from the FORS key, reach the key's root.
example (f : ByteArray → Vector UInt8 32) (pk : Cryptography.Sphincs.PublicKey)
    (m : Cryptography.Sphincs.Message) (sig : Cryptography.Sphincs.Signature)
    (d : Cryptography.Sphincs.MessageDigest)
    (hd : (Cryptography.Sphincs.hMsg (Cryptography.Sphincs.pureHash f) sig.randomizer pk.pkSeed
      pk.root m).run = d) :
    (Cryptography.Sphincs.verifyWith (Cryptography.Sphincs.pureHash f) pk m sig).run = true ↔
      ∃ bottomRoot middleRoot,
        (Cryptography.Sphincs.layerRoot (Cryptography.Sphincs.pureHash f) pk.pkSeed .bottom
          (Cryptography.Sphincs.digestIndex d)
          (Cryptography.Sphincs.forsRecover (Cryptography.Sphincs.pureHash f) pk.pkSeed
            (Cryptography.Sphincs.digestIndex d) (Cryptography.Sphincs.digestLeaves d)
            sig.fors).run
          sig.bottom).run = some bottomRoot ∧
        (Cryptography.Sphincs.layerRoot (Cryptography.Sphincs.pureHash f) pk.pkSeed .middle
          (Cryptography.Sphincs.digestIndex d) bottomRoot sig.middle).run = some middleRoot ∧
        (Cryptography.Sphincs.layerRoot (Cryptography.Sphincs.pureHash f) pk.pkSeed .top
          (Cryptography.Sphincs.digestIndex d) middleRoot sig.top).run = some pk.root :=
  Cryptography.Sphincs.verify_iff_layerRoot hd

-- A random-oracle game proof drops an earlier run whose output it never reads.
example {ι : Type} [DecidableEq ι] {spec : OracleSpec ι}
    [∀ t : spec.Domain, SampleableType (spec.Range t)] {α β γ : Type} [MeasurableSpace γ]
    (oa : OracleComp spec α) (ob : OracleComp spec β) (cache : spec.QueryCache)
    (f : β → ProbComp γ) :
    𝒟[(simulateQ spec.randomOracle oa).run cache >>= fun w ↦
        (simulateQ spec.randomOracle ob).run w.2 >>= fun v ↦ f v.1] =
      𝒟[(simulateQ spec.randomOracle ob).run cache >>= fun v ↦ f v.1] :=
  Cryptography.HashSig.evalDist_simulateQ_run_bind_discard oa ob cache f
