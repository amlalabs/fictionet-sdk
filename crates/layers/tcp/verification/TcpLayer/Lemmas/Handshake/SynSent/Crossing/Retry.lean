import TcpLayer.Lemmas.PathRetry.Unacked
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.ProcRow.CrossingNativeFlight
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Step
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Row
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived

/-! # The path retry over the SYN-SENT crossing `<SYN>`

A `<SYN>` without ACK in SYN-SENT (simultaneous open, RFC 9293 section
3.10.7.3) moves the row to SYN-RECEIVED under a new `Agreed`. The row keeps
its flight table (`crossing_native_flight`), SND.UNA, SND.MAX and its FIN;
before the crossing our SYN is not acknowledged, so the table is empty and
idle (`RowPathRetry.bare_of_unacked`), and the arrival without ACK keeps
every outstanding position (`outstanding_snoc_received_noAck`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerPathRetry

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopHandshakeSynSentCrossingRetry

open TcpLayerTopHandshakeSynSentCrossingStep (crossingInc crossingInc_entries)

/-- `RowRetry` over the crossing `<SYN>`. -/
theorem crossing_retry {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row after : conn.Conn B E} {clock : U64}
    {mss : Option U16} {ws : Option U8} {sack_perm : fictionet_proto_tcp.segment.Permitted}
    {seg : arrive.Seg} {bytes : Slice U8} {shift : U8} {v : U64}
    {init : List (Inc Msg)} {inc : Inc Msg} {a' : Agreed} {x : Rx} {m : RecvMore}
    (noAck : ((seg.flags &&& arrive.ACK) != 0#u8) = false)
    (noRst : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (synSet : ((seg.flags &&& arrive.SYN) != 0#u8) = true)
    (room : arrive.Conn.send_mss_for bR bM eR eM { row with now := clock, owes := true } mss
      (core.option.Option.is_some seg.stamps) = ok v)
    (positive : v ≠ 0#u64) (hshift : shift.val ≤ 14)
    (state : row.state = .SynSent)
    (arrival : arrive.Conn.arrive_syn_sent bR bM eR eM { row with now := clock } mss ws sack_perm
      seg bytes shift = ok (.None, after))
    (wf : FlightSlotWf lwE row.flight row.send.iss row.send.una row.send.max row.send_buffer.len)
    (una : row.send.una = row.send.iss) (unsynced : row.send.max.val ≤ row.send.iss.val + 1)
    (matched : RowMatchesInc deviceMtu lwB lwE l nm row inc) (finNone : ourFinSeq inc.proto = none)
    (rxNoAck : x.seg.header.flags.ack = false) :
    RowRetry lwE row (init ++ [inc]) → RowRetry lwE after (init ++ [crossingInc inc a' x m]) := by
  have four : HasFourTuple row.state := by rw [state]; trivial
  obtain ⟨after', arrival', -, -, -, -, -, -, -, -, -, -, sameUna, sameMax, sameFin, -⟩ :=
    TcpLayerTopHandshakeSynSentCrossingRow.arrive_syn_sent_crossing_facts bR bM eR eM
      { row with now := clock } mss ws sack_perm seg bytes shift v noAck noRst synSet room
      positive hshift
      (TcpLayerTopHandshakeSynSentCrossingRow.crossing_reads_window bR bM eR eM
        noAck noRst synSet room positive hshift arrival)
  rw [arrival] at arrival'
  obtain rfl := (Prod.mk.inj (TcpLayerArrive.ok_inj arrival')).2
  have tracked := TcpLayerTopHandshakeSynSentCrossingProcRow.crossing_native_flight bR bM eR eM
    row clock mss ws sack_perm seg bytes shift v noAck noRst synSet room positive hshift state
    after arrival |>.1
  have unaVal : after.send.una.val = row.send.una.val := congrArg UScalar.val sameUna
  have maxVal : after.send.max.val = row.send.max.val := congrArg UScalar.val sameMax
  refine RowRetry.of_unacked wf four (le_of_eq (congrArg UScalar.val una)) unsynced tracked
    (fun _ at_ sent _ => ?_) (fun _ old pos low high => ?_)
  · rw [sameFin] at sent
    exact (fin_unsent_of_ourFinSeq_none matched four finNone at_ sent).elim
  · rw [crossingInc_entries, TcpLayerTopDataRfcRx.proj_snoc_received,
      outstanding_snoc_received_noAck _ _ _ rxNoAck,
      TcpLayerTopDataAgreedIndep.outstanding_agreed _ inc.agreed]
    exact old pos (by omega) (by omega)

end TcpLayerTopHandshakeSynSentCrossingRetry
