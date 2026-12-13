import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Flight.Receive

/-! # The flight clause of the processed ESTABLISHED, FIN-WAIT-1 or FIN-WAIT-2 row

`go_slice_flight`: the `flight` clause of `RowSlotWfWith` for the row that
`arrive_open_general_with` leaves from an open data row
(`TcpLayerFlight.arrive_open_general_preserves_planning_flight`: the ACK stage
acknowledges the table, `Flight::acknowledge`, and the receive tail keeps it). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopDataGeneralClassify

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

theorem go_slice_flight {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {c c' : conn.Conn B E} {a : Agreed} {p : List Event}
    {rs : ReceiveState} {seg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8} {ce : Bool}
    {reply : arrive.Reply}
    (env : OpenEnv deviceMtu lwB lwE c a p rs)
    (state : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (receiveRing : RingWf lwB c.recv_buffer)
    (earlyRuns : TcpLayerSackInv.RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val (c.recv.next.val +
        ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (window : c.recv.next.val ≤ c.recv.edge.val) (edge : c.recv.edge.val < seq.LIMIT.val)
    (fits : seg.at.val + seg.text.val ≤ bytes.length)
    (native : arrive.Conn.arrive_open_general_with iR iM eR eM c seg bytes sack sackLen ce =
      ok (reply, c')) :
    FlightSlotWf lwE c'.flight c'.send.iss c'.send.una c'.send.max c'.send_buffer.len := by
  have sendWidth : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  exact (TcpLayerFlight.arrive_open_general_preserves_planning_flight iR iM eR eM lwB lwE
    env.flight.planning state env.cold env.send_buf env.sacked env.iss_lo
    (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
    env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
    (by have := env.una_le_max; have := env.max_lim; omega) env.send_shift env.cong
    env.rtt_valid env.rtt_bounded sendWidth receiveRing earlyRuns window edge fits native).slot

end TcpLayerTopDataGeneralClassify
