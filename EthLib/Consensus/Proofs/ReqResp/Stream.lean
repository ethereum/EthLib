module

public import EthLib.Consensus.ReqResp.Stream
public import Mathlib.Data.List.Forall2
import EthLib.Base.Except
import EthLib.Consensus.Proofs.ReqResp.Chunk
import EthLib.Networking.Proofs.ReqResp.Stream

/-!
# `Consensus.Proofs.ReqResp.Stream`

The reader of a response stream at a fork reads chunks that the decoder of one chunk accepts.

Each chunk has the fork of its context bytes, and the bounds of that fork.

A request that the responder reads at a fork is a payload that decodes and deserializes.
-/

@[expose] public section

namespace EthLib.Consensus.Proofs.ReqResp.Stream

open Base Networking.ReqResp Serialization.Ssz
open Networking.Proofs.ReqResp.Encoding Networking.Proofs.ReqResp.Stream
open Consensus.Proofs.ReqResp.Chunk

variable {preset : Preset} {config : Config} {genesisValidatorsRoot : Root} {fork : Fork}
  {id : ProtocolId}

/-- A successful chunk has the fork of its context bytes, whatever follows them. -/
private theorem responseChunkFork_success_append {context rest : ByteArray}
    (hsize : context.size = id.contextBytes) :
    responseChunkFork config genesisValidatorsRoot fork id
        (⟨#[ResponseCode.success.toByte]⟩ ++ context ++ rest) =
      contextFork config genesisValidatorsRoot fork id context := by
  have hlen : context.data.toList.length = id.contextBytes := by
    rw [Array.length_toList]
    exact hsize
  have hs : ResponseCode.ofByte ResponseCode.success.toByte = .success := by decide
  simp [responseChunkFork, ByteArray.data_append, hs, List.take_left' hlen]

/-- A part that reads alone as a success at its own bounds is a chunk that the decoder accepts.

The decoder gives it the fork of its context bytes. -/
private theorem decodeChunkAtFork_of_successPart {p : List UInt8} {c : ResponseChunk}
    (mem : id ∈ protocolIds fork)
    (h : SuccessPart config.MAX_PAYLOAD_SIZE id.contextBytes
      (successBounds preset config genesisValidatorsRoot fork id) p c) :
    ∃ chunkFork, contextFork config genesisValidatorsRoot fork id c.context = .ok chunkFork ∧
      decodeChunkAtFork preset config genesisValidatorsRoot fork id ⟨p.toArray⟩ =
        .ok (chunkFork, c) := by
  obtain ⟨hcode, typeBounds, hb, hd⟩ := h
  -- The context bytes name a fork, and that fork has the bounds of the chunk.
  obtain ⟨chunkFork, hf, hfb⟩ := bind_ok_iff.mp hb
  refine ⟨chunkFork, hf, ?_⟩
  -- The chunk is the code of a success, then its context bytes, then its payload.
  obtain ⟨-, hctx, q, hq, -⟩ := decodeResponseChunk_eq_ok_iff.mp hd
  rw [hcode] at hq hctx
  simp only [↓reduceIte] at hctx
  unfold decodeChunkAtFork
  rw [hq] at hd ⊢
  simp only [List.contains_iff_mem.mpr mem, ↓reduceIte, responseChunkFork_success_append hctx,
    hf, hfb, hd, bind, Except.bind, Except.mapError, pure, Except.pure]

/-- A read at a fork is a run of chunks that the chunk decoder accepts, then the bytes after it. -/
theorem decodeChunkAtFork_of_readResponseStreamAtFork {maxChunks : Nat} {bs : ByteArray}
    {read : StreamRead ResponseChunkError}
    -- The reader at the fork returns this read.
    (h : readResponseStreamAtFork preset config genesisValidatorsRoot fork id maxChunks bs =
      .ok read) :
    -- The bytes split into one part per chunk, then a tail.
    ∃ parts tail, bs.data.toList = parts.flatten ++ tail ∧
      -- At the end of the stream the tail is empty.
      (read.stop = .endOfStream → tail = []) ∧
      -- Each chunk is a success.
      List.Forall₂ (fun p c => c.code = .success ∧
        -- Its context bytes name a fork.
        ∃ chunkFork, contextFork config genesisValidatorsRoot fork id c.context = .ok chunkFork ∧
        -- The decoder of one chunk reads its part as that fork and the chunk.
        decodeChunkAtFork preset config genesisValidatorsRoot fork id ⟨p.toArray⟩ =
          .ok (chunkFork, c)) parts read.chunks := by
  unfold readResponseStreamAtFork at h
  by_cases mem : (protocolIds fork).contains id
  · simp only [mem, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
    subst h
    obtain ⟨parts, tail, hl, hf, hs⟩ := exists_parts_readResponseStream (lift := .chunk)
      (maxPayloadSize := config.MAX_PAYLOAD_SIZE) (contextBytes := id.contextBytes)
      (bounds := successBounds preset config genesisValidatorsRoot fork id) maxChunks bs
    refine ⟨parts, tail, hl, hs, hf.imp fun _ _ hp => ⟨hp.1, ?_⟩⟩
    exact decodeChunkAtFork_of_successPart (List.contains_iff_mem.mp mem) hp
  · have notMem : id ∉ protocolIds fork := fun m => mem (List.contains_iff_mem.mpr m)
    simp [notMem, throw, throwThe, MonadExceptOf.throw] at h

/-! ## The responding side -/

/-- A responder reads a value from a request exactly when its payload decodes and deserializes. -/
theorem handleRequestAtFork_eq_ok_some_iff {bs : ByteArray} {value : Value} :
    -- The responder reads this value from the request.
    handleRequestAtFork preset config fork id bs = .ok (some value) ↔
      -- The fork defines the protocol version.
      id ∈ protocolIds fork ∧
      -- The protocol has a request type.
      ∃ desc typeBounds ssz, requestDesc preset config fork id = some desc ∧
        -- These are the payload bounds of that type.
        payloadBounds config.MAX_PAYLOAD_SIZE desc = typeBounds ∧
        -- The bytes are one payload within those bounds, with these SSZ bytes.
        decodePayload config.MAX_PAYLOAD_SIZE typeBounds.minLength typeBounds.maxLength bs =
          .ok ssz ∧
        -- Those SSZ bytes deserialize as the request type, to the value.
        deserialize desc ssz = .ok value := by
  unfold handleRequestAtFork
  by_cases mem : id ∈ protocolIds fork
  · cases hd : requestDesc preset config fork id with
    | none =>
      cases hh : handleRequest config.MAX_PAYLOAD_SIZE none bs <;>
        simp [mem, requestBounds, hd, hh, throw, throwThe, MonadExceptOf.throw, pure, Except.pure]
    | some desc =>
      generalize hb : payloadBounds config.MAX_PAYLOAD_SIZE desc = typeBounds
      cases hh : handleRequest config.MAX_PAYLOAD_SIZE (some typeBounds) bs with
      | payload ssz =>
        have hp := handleRequest_some_eq_payload_iff.mp hh
        cases hs : deserialize desc ssz <;>
          simp [mem, requestBounds, hd, hb, hh, hp, hs, bind, Except.bind, Except.mapError,
            pure, Except.pure]
      | respondInError e =>
        have hn : ∀ ssz, decodePayload config.MAX_PAYLOAD_SIZE typeBounds.minLength
            typeBounds.maxLength bs ≠ .ok ssz :=
          fun ssz hp => by simp [handleRequest_some_eq_payload_iff.mpr hp] at hh
        simp [mem, requestBounds, hd, hb, hh, hn, throw, throwThe, MonadExceptOf.throw]
  · simp [mem, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

/-- A responder reads no value from a request exactly when the protocol has no request content.

The fork defines the protocol, and the request has no byte. -/
theorem handleRequestAtFork_eq_ok_none_iff {bs : ByteArray} :
    handleRequestAtFork preset config fork id bs = .ok none ↔
      id ∈ protocolIds fork ∧ requestDesc preset config fork id = none ∧
        bs = ByteArray.empty := by
  unfold handleRequestAtFork
  by_cases mem : id ∈ protocolIds fork
  · cases hd : requestDesc preset config fork id with
    | none =>
      cases hh : handleRequest config.MAX_PAYLOAD_SIZE none bs with
      | payload ssz =>
        obtain ⟨rfl, rfl⟩ := handleRequest_none_eq_payload_iff.mp hh
        simp [mem, requestBounds, hd, hh, pure, Except.pure]
      | respondInError e =>
        have hb : bs ≠ ByteArray.empty := fun hb =>
          by simp [handleRequest_none_eq_payload_iff.mpr ⟨hb, rfl⟩] at hh
        simp [mem, requestBounds, hd, hh, hb, throw, throwThe, MonadExceptOf.throw]
    | some desc =>
      cases hh : handleRequest config.MAX_PAYLOAD_SIZE
          (some (payloadBounds config.MAX_PAYLOAD_SIZE desc)) bs with
      | payload ssz =>
        cases hs : deserialize desc ssz <;>
          simp [mem, requestBounds, hd, hh, hs, bind, Except.bind, Except.mapError, pure,
            Except.pure]
      | respondInError e =>
        simp [mem, requestBounds, hd, hh, throw, throwThe, MonadExceptOf.throw]
  · simp [mem, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

end EthLib.Consensus.Proofs.ReqResp.Stream
