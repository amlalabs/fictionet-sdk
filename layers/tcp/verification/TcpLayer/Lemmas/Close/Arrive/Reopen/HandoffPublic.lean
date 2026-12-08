import LayerOnTime
import TcpLayer.Lemmas.Close.Arrive.Reopen.HandoffOnTime
import TcpLayer.Lemmas.Close.Arrive.Common.TimeWaitSendClean

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveReopen
open TcpLayerTopRowsInvPlus

set_option autoImplicit false

namespace TcpLayerTopCloseArriveHandoff

variable {M B E R O : Type} {mem : memory.Memory M B E R O} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Array U8 32#usize}
  {original start clocked stepped final : Tcp M B E R O}
  {donor listener : Usize} {previous next closed prepared accepted : conn.Conn B E}
  {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
  {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
  {ce : Bool} {now clock : U64} {syns : Syns}
  {cs after : Nat → List (Inc Msg)} {l beforeEvents : List (CallsEv Msg)} {h : List LayerEv}
  {input : Bl}

/-- The public arrival commits both slot writes. Its records witness carries
the ordinary LISTEN acceptance across the native handoff marker. -/
theorem public_handoff_of_accepted
    (before : TcpTopRel mem laws config key stepped (l ++ beforeEvents) h)
    (publicRun : ∀ result afterHost, Tcp.take_general mem start net bytes syns ce now =
      ok (result, afterHost) → (tcpTakes mem).arrive original now input = ok (.Done, afterHost))
    (clockRead : Tcp.step_clock mem start now = ok (clock, clocked))
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (segment : arrive.seg_of decoded (Slice.len bytes) = ok seg)
    (keep : syn_ignored seg.flags syns net = ok false)
    (findDonor : Tcp.find_for mem clocked net decoded.fields.source_port decoded.fields.destination_port =
      ok (some donor))
    (tick : Tcp.tick_row_for_take mem clocked donor clock = ok (false, stepped))
    (run : AcceptedHandoff mem stepped final donor listener net bytes decoded seg ce clock
      previous next closed prepared accepted)
    (rx : Rx) (more : RecvMore)
    (atTime : rx.t = (tcpHostForm config.receive_bytes key).clock l now)
    (below : tcpReading.below (downs h) (.record input) =
      .host (.segment (endsToPair accepted.ends).remoteSocket.address
        (endsToPair accepted.ends).localSocket.address (rx.input more))) :
    let events := handoffEvents (slotRecordId donor previous) (slotRecordId listener next)
      (endsToPair accepted.ends) rx more
    let lf := (l ++ beforeEvents) ++ events
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog lf) after →
    ClockInv mem laws config.receive_bytes key final lf →
    HostQueueInv mem laws final lf →
    RowsInv mem laws config key final after lf →
    NotBeforeInv mem laws final after lf →
    DueInv mem laws final after lf →
    (tcpHostForm config.receive_bytes key).At rx.t beforeEvents →
    OnTime (tcpHostForm config.receive_bytes key) l beforeEvents rx.t rx.t →
    OnTime (tcpHostForm config.receive_bytes key) (l ++ beforeEvents) events rx.t rx.t →
    (RecordsInv laws original cs → RecordsInv laws stepped cs) →
    (∀ n, n ≠ slotRecordId donor previous → n ≠ slotRecordId listener next → after n = cs n) →
    LastRecords (runsLaw laws) prepared (after (slotRecordId listener next)) →
    prepared.send.max = prepared.send.iss →
    TimeWaitTakenRecords mem laws config key original cs l h now input := by
  dsimp only
  intro reads afterClock queue rows notBefore due atBefore onTimeBefore onTime carryRecords otherRecords ordinary unsent
  have taken := take_general_accepted_handoff mem clockRead decode segment keep findDonor tick run
  have related := tcpTopRel_after_handoff before (slotRecordId donor previous)
    (slotRecordId listener next) (endsToPair accepted.ends) rx more input below
    reads afterClock queue rows notBefore due
  let events := handoffEvents (slotRecordId donor previous) (slotRecordId listener next)
    (endsToPair accepted.ends) rx more
  have records : RecordsStep mem laws config key original cs final ((l ++ beforeEvents) ++ events) :=
    ⟨after, reads, rows, notBefore, due, fun old =>
      AcceptedHandoff.records_after mem run (carryRecords old) otherRecords ordinary unsent⟩
  have atEvents : (tcpHostForm config.receive_bytes key).At rx.t events := handoff_at rx.t rfl
  have atAll := at_append atBefore atEvents
  have onTimeAll : OnTime (tcpHostForm config.receive_bytes key) l (beforeEvents ++ events) rx.t rx.t := by
    intro recovery
    rw [← List.append_assoc]
    exact onTime (onTimeBefore recovery)
  exact ⟨final, beforeEvents ++ events, publicRun _ _ taken,
    by simpa only [List.append_assoc] using related,
    by simpa only [List.append_assoc] using records, atTime ▸ atAll, atTime ▸ onTimeAll⟩

#print axioms public_handoff_of_accepted

end TcpLayerTopCloseArriveHandoff
