import TcpLayer.Effect.Tcp.TakeGeneral

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopCloseArriveReopen

variable {M B E R O : Type} (mem : memory.Memory M B E R O)

/-- An eligible SYN has selected a listener, but its send-room check prevents
the handoff before either row is written. -/
theorem time_wait_handoff_no_room {host : Tcp M B E R O} {donor listener : Usize}
    {net : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : arrive.Seg} {previous next : conn.Conn B E}
    (syn : ((seg.flags &&& arrive.SYN) != 0#u8) = true)
    (donorRead : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row host.rows donor = ok (some previous))
    (donorState : previous.incarnation.state = .TimeWait)
    (findListener : Tcp.find_for_with true mem host net decoded.fields.source_port
      decoded.fields.destination_port = ok (some listener))
    (listenerRead : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row host.rows listener = ok (some next))
    (fresh : arrive.Conn.may_hand_off_time_wait mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst previous seg next.settings.offer_timestamps = ok true)
    (noRoom : Tcp.listen_syn_would_owe_reset_with_mtu mem host listener seg decoded.options.mss net 0#u32 =
      ok true) :
    Tcp.time_wait_handoff mem host donor net decoded.fields.source_port decoded.fields.destination_port
      seg decoded.options.mss 0#u32 = ok (.Err ()) :=
  TcpEffect.time_wait_handoff_listener_check mem syn donorRead donorState findListener listenerRead fresh noRoom

/-- The refused handoff answers with the donor's slot and the host from the
first tick. Neither row is written and no reply is queued by the arrival. -/
theorem take_general_handoff_no_room {host clocked stepped : Tcp M B E R O}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {now clock : U64} {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
    {donor : Usize}
    (clockRead : Tcp.step_clock mem host now = ok (clock, clocked))
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (segment : arrive.seg_of decoded (Slice.len bytes) = ok seg)
    (keep : syn_ignored seg.flags syns net = ok false)
    (findDonor : Tcp.find_for mem clocked net decoded.fields.source_port decoded.fields.destination_port =
      ok (some donor))
    (tick : Tcp.tick_row_for_take mem clocked donor clock = ok (false, stepped))
    (noRoom : Tcp.time_wait_handoff mem stepped donor net decoded.fields.source_port
      decoded.fields.destination_port seg decoded.options.mss 0#u32 = ok (.Err ())) :
    Tcp.take_general mem host net bytes syns ce now = ok (.Row donor, stepped) :=
  TcpLayerTakeGeneral.take_general_of_live_row mem clockRead decode segment keep findDonor tick
    (.noSendRoom noRoom)

end TcpLayerTopCloseArriveReopen
