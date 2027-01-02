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

The session export runs the session at the fork of the head, one event at a time.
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

open EthLib.Networking.Devp2p (ForkSchedule)

/-- At any fork but PQ, the session export runs the session at the fork of the head. -/
theorem ethSessionOf_eq_of_activeFork {version number timestamp : Nat} {forkSchedule : ByteArray}
    {events : List (Bool × Nat × ByteArray)} {v : EthVersion} {s : ForkSchedule}
    {fork : Base.Fork} (hv : EthVersion.ofNumber? version = some v)
    (hs : Networking.Devp2p.Exports.readForkSchedule forkSchedule = .ok s)
    (hf : s.config.activeFork number timestamp = some fork) (hpq : fork ≠ .pq) :
    ethSessionOf (version, forkSchedule, number, timestamp, events) =
      ethOutcomesFrom v s number timestamp fork (EthSession.init v) 0 events := by
  simp [ethSessionOf, ethSessionHead, hv, hs, hf, hpq, bind, Except.bind, pure, Except.pure]

/-- A head that reaches no fork of the schedule makes the session export fail with code 0. -/
theorem ethSessionOf_eq_error_of_activeFork_eq_none {version number timestamp : Nat}
    {forkSchedule : ByteArray} {events : List (Bool × Nat × ByteArray)} {v : EthVersion}
    {s : ForkSchedule} (hv : EthVersion.ofNumber? version = some v)
    (hs : Networking.Devp2p.Exports.readForkSchedule forkSchedule = .ok s)
    (hf : s.config.activeFork number timestamp = none) :
    ethSessionOf (version, forkSchedule, number, timestamp, events) =
      .error (0, "the head reaches no fork of the schedule") := by
  simp only [ethSessionOf, ethSessionHead, hv, hs, hf, bind, Except.bind,
    EthLib.Exports.rejectArgument,
    EthLib.Exports.toResult, Except.mapError]
  rfl

/-- A head at PQ makes the session export fail with code 0. -/
theorem ethSessionOf_eq_error_of_activeFork_eq_pq {version number timestamp : Nat}
    {forkSchedule : ByteArray} {events : List (Bool × Nat × ByteArray)} {v : EthVersion}
    {s : ForkSchedule} (hv : EthVersion.ofNumber? version = some v)
    (hs : Networking.Devp2p.Exports.readForkSchedule forkSchedule = .ok s)
    (hf : s.config.activeFork number timestamp = some .pq) :
    ethSessionOf (version, forkSchedule, number, timestamp, events) =
      .error (0, s!"fork {Base.Fork.pq.name} not yet specified") := by
  simp only [ethSessionOf, ethSessionHead, hv, hs, hf, bind, Except.bind,
    EthLib.Exports.rejectArgument,
    EthLib.Exports.toResult, Except.mapError, ite_true]
  rfl

/-- A sent event that the session sends at the fork is one step of the session. -/
theorem ethOutcomesFrom_sent {v : EthVersion} {s : ForkSchedule} {number timestamp index id : Nat}
    {fork : Base.Fork} {session next : EthSession} {data : ByteArray}
    {events : List (Bool × Nat × ByteArray)} {m : Message}
    (hm : Message.decode v id data = .ok m) (h : sendEth fork session m = some next) :
    ethOutcomesFrom v s number timestamp fork session index ((true, id, data) :: events) =
      (("sent", next.pendingRequests.length) :: ·) <$>
        ethOutcomesFrom v s number timestamp fork next (index + 1) events := by
  simp [ethOutcomesFrom, ethStep, hm, h, bind, Except.bind, EthLib.Exports.toResult,
    Except.mapError, pure, Except.pure]

/-- A sent event that the session refuses at the fork leaves the session as it is. -/
theorem ethOutcomesFrom_refused {v : EthVersion} {s : ForkSchedule}
    {number timestamp index id : Nat} {fork : Base.Fork} {session : EthSession}
    {data : ByteArray} {events : List (Bool × Nat × ByteArray)} {m : Message}
    (hm : Message.decode v id data = .ok m) (h : sendEth fork session m = none) :
    ethOutcomesFrom v s number timestamp fork session index ((true, id, data) :: events) =
      (("refused", session.pendingRequests.length) :: ·) <$>
        ethOutcomesFrom v s number timestamp fork session (index + 1) events := by
  simp [ethOutcomesFrom, ethStep, hm, h, bind, Except.bind, EthLib.Exports.toResult,
    Except.mapError, pure, Except.pure]

/-- A received event that the session takes at the fork is one step of the session. -/
theorem ethOutcomesFrom_received {v : EthVersion} {s : ForkSchedule}
    {number timestamp index id : Nat} {fork : Base.Fork} {session next : EthSession}
    {data : ByteArray} {events : List (Bool × Nat × ByteArray)} {m : Message}
    {verdict : EthVerdict}
    -- The data of the event decodes to the message `m`.
    (hm : Message.decode v id data = .ok m)
    -- The session takes `m` at the fork, which gives the session `next` and the verdict.
    (h : receiveEth s number timestamp fork session m = .ok (next, verdict)) :
    -- The first outcome is the verdict and the number of pending requests of `next`.
    ethOutcomesFrom v s number timestamp fork session index ((false, id, data) :: events) =
      ((match verdict with | .accept => "accept" | .discard => "discard",
        next.pendingRequests.length) :: ·) <$>
        -- The other outcomes are those of the later events, from the session `next`.
        ethOutcomesFrom v s number timestamp fork next (index + 1) events := by
  cases verdict <;>
    simp [ethOutcomesFrom, ethStep, hm, h, bind, Except.bind, EthLib.Exports.toResult,
      Except.mapError, pure, Except.pure]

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
