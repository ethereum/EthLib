module

public import EthLib.Execution.Exports.Network
public import EthLib.Execution.Exports.Session
public import EthLib.Execution.Exports.Snap
public import EthLib.Execution.Proofs.Network.Message
import all EthLib.Execution.Exports.Network
import all EthLib.Execution.Exports.Session
import all EthLib.Execution.Exports.Snap
import all EthLib.Base.Exports.Result

/-!
# Proofs: the decoding exports of the eth and snap messages, and the eth session export

Once the version and the message read, each decoding export returns its data.

That data is what encoding the decoded message gives.

The session export runs the session at the fork that the schedule activates at the head.
-/

@[expose] public section

namespace EthLib.Execution.Network.Exports

/-- Once the version and the message read, the eth export returns the data. -/
theorem decodeExport_eq_ok {version id : UInt64} {data : ByteArray} {v : EthVersion}
    {m : Message} (hv : readVersion version = .ok v)
    (hm : Message.decode v id.toNat data = .ok m) :
    decodeExport version id data = .ok data := by
  simp [decodeExport, hv, hm, bind, Except.bind, Except.mapError, pure, Except.pure,
    EthLib.Exports.toResult]

/-- The data that the eth export returns is the encoding of the decoded message. -/
theorem decodeExport_eq_encode {version id : UInt64} {data : ByteArray} {v : EthVersion}
    {m : Message} (hv : readVersion version = .ok v)
    (hm : Message.decode v id.toNat data = .ok m) :
    decodeExport version id data = m.encode.mapError fun e => (e.code, ethMessage e) := by
  simp [decodeExport_eq_ok hv hm, Message.encode_of_decode hm, Except.mapError]

/-! ## The eth session at the fork of the head -/

open EthLib.Networking.Devp2p (Schedule)

/-- The session export runs the session at the fork that the schedule activates at the head.

It holds below PQ, which the execution exports reject. -/
theorem ethSessionOf_eq_of_activeFork {version number timestamp : Nat} {schedule : ByteArray}
    {events : List (Bool × Nat × ByteArray)} {v : EthVersion} {s : Schedule}
    {fork : Base.Fork} (hv : EthVersion.ofNumber? version = some v)
    (hs : Networking.Devp2p.Exports.readSchedule schedule = .ok s)
    (hf : s.config.activeFork number timestamp = some fork) (hpq : fork ≠ .pq) :
    ethSessionOf (version, schedule, number, timestamp, events) =
      ethOutcomesOf v s number timestamp fork events := by
  simp [ethSessionOf, hv, hs, hf, hpq, bind, Except.bind]

/-- A head that reaches no fork of the schedule makes the session export fail with code 0. -/
theorem ethSessionOf_eq_error_of_activeFork {version number timestamp : Nat}
    {schedule : ByteArray} {events : List (Bool × Nat × ByteArray)} {v : EthVersion}
    {s : Schedule} (hv : EthVersion.ofNumber? version = some v)
    (hs : Networking.Devp2p.Exports.readSchedule schedule = .ok s)
    (hf : s.config.activeFork number timestamp = none) :
    ethSessionOf (version, schedule, number, timestamp, events) =
      .error (0, "the head reaches no fork of the schedule") := by
  simp only [ethSessionOf, hv, hs, hf, bind, Except.bind, EthLib.Exports.rejectArgument,
    EthLib.Exports.toResult, Except.mapError]
  rfl

/-- A message that the node sends first is sent exactly when the session sends it at the fork
that the schedule activates at the head. -/
theorem ethSessionOf_send_of_activeFork {version number timestamp id : Nat}
    {schedule data : ByteArray} {v : EthVersion} {s : Schedule} {fork : Base.Fork}
    {m : Message}
    (hv : EthVersion.ofNumber? version = some v)
    (hs : Networking.Devp2p.Exports.readSchedule schedule = .ok s)
    (hf : s.config.activeFork number timestamp = some fork) (hpq : fork ≠ .pq)
    (hm : Message.decode v id data = .ok m) :
    ethSessionOf (version, schedule, number, timestamp, [(true, id, data)]) =
      .ok [match sendEth fork (EthSession.init v) m with
        | some next => ("sent", next.pending.length)
        | none => ("refused", (EthSession.init v).pending.length)] := by
  rw [ethSessionOf_eq_of_activeFork hv hs hf hpq]
  cases h : sendEth fork (EthSession.init v) m <;>
    simp [ethOutcomesOf, hm, h, bind, Except.bind, pure, Except.pure, EthLib.Exports.toResult,
      Except.mapError, forIn, List.zipIdx]

end EthLib.Execution.Network.Exports

namespace EthLib.Execution.Network.Snap.Exports

/-- Once the version and the message read, the snap export returns the data. -/
theorem decodeExport_eq_ok {version id : UInt64} {data : ByteArray} {v : SnapVersion}
    {m : SnapMessage} (hv : readVersion version = .ok v)
    (hm : SnapMessage.decode v id.toNat data = .ok m) :
    decodeExport version id data = .ok data := by
  simp [decodeExport, run, hv, hm, bind, Except.bind, Except.mapError, pure, Except.pure,
    EthLib.Exports.toResult]

/-- The data that the snap export returns is the encoding of the decoded message. -/
theorem decodeExport_eq_encode {version id : UInt64} {data : ByteArray} {v : SnapVersion}
    {m : SnapMessage} (hv : readVersion version = .ok v)
    (hm : SnapMessage.decode v id.toNat data = .ok m) :
    decodeExport version id data = run m.encode := by
  simp [decodeExport_eq_ok hv hm, SnapMessage.encode_of_decode hm, run, Except.mapError,
    EthLib.Exports.toResult]

end EthLib.Execution.Network.Snap.Exports
