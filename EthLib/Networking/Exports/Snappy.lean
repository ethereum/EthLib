module

public import EthLib.Base.Exports
public import EthLib.Networking.Snappy.Compress
public import EthLib.Networking.Snappy.Frame
public import EthLib.Networking.Snappy.FrameEncode

/-!
# `Exports.Snappy`

C-ABI exports for Snappy blocks and frames, callable from the Python C extension.

A rejected input comes back as the code of its error, and a message that ends with the fault.

A block error and a frame error never share a code.
-/

public section

namespace EthLib.Networking.Snappy.Exports

open EthLib.Exports (ExportError Result toResult)

/-- A rejected block reaches Python with its code, and its message is the printed error. -/
instance : ExportError SnappyError where
  code := SnappyError.code
  message := reprStr

/-- A rejected stream reaches Python with its code, and its message is the printed error. -/
instance : ExportError FrameError where
  code := FrameError.code
  message := reprStr

/-- The data of a Snappy block. -/
@[export eth_snappy_decompress]
def decompressExport (block : ByteArray) : Result ByteArray :=
  toResult "block rejected" (decompress block)

/-- The block that the compressor writes for the data, or a refusal of more than 2^32 - 1 bytes. -/
@[export eth_snappy_compress]
def compressExport (data : ByteArray) : Result ByteArray :=
  toResult "input rejected" (compressChecked data)

/-- The data of a framed stream. -/
@[export eth_snappy_decode_frames]
def decodeFramesExport (stream : ByteArray) : Result ByteArray :=
  toResult "stream rejected" (decodeFrames stream)

/-- The framed stream that holds the data in uncompressed chunks. -/
@[export eth_snappy_encode_frames_literal]
def encodeFramesUncompressedExport (data : ByteArray) : Result ByteArray :=
  pure (encodeFramesUncompressed data)

/-- The framed stream that holds the data, each chunk compressed when that makes it shorter. -/
@[export eth_snappy_encode_frames]
def encodeFramesExport (data : ByteArray) : Result ByteArray :=
  pure (encodeFrames data)

/-- The masked CRC-32C that a data chunk stores for the data. -/
@[export eth_snappy_masked_crc]
def maskedCrcExport (data : ByteArray) : Result UInt64 :=
  pure (maskedCrc data).toUInt64

end EthLib.Networking.Snappy.Exports
