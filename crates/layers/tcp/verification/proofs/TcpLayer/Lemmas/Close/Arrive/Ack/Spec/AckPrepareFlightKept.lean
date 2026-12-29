import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceHoldSource

/-! # The stages of `accept_ack` before `advance_una_inner` keep the flight table

`ingest_sack_blocks` writes the scoreboard, the episode's segment count and
the cold mask; `handle_ece` writes the cold mask, the timers, the congestion
state, the ECN state and CUBIC. Neither touches `flight`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopCloseArriveAckSpec

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

theorem ingest_sack_blocks_flight (lwE : PoolProofs.Lawful eR eM) {c c' : conn.Conn B E}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {inspect learned : Bool} {newUna : U64}
    (h : arrive.Conn.ingest_sack_blocks iR iM eR eM c sack sack_len inspect newUna = ok (learned, c'))
    (hinv : TcpLayerSackInv.SackBoardInv lwE c)
    (huna_lim : c.incarnation.send.una.val < seq.LIMIT.val) :
    c'.flight = c.flight := by
  obtain ⟨learned', sk, segments, mask, _, hrun, -⟩ :=
    ingest_sack_blocks_total_spec iR iM eR eM lwE c sack sack_len inspect newUna hinv huna_lim
  rw [hrun] at h
  obtain ⟨-, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj h)
  rfl

theorem handle_ece_flight {c d : conn.Conn B E}
    (h : arrive.Conn.handle_ece iR iM eR eM c = ok d)
    (hwf : CongestionWf c.incarnation.congestion c.incarnation.cc.cubic) :
    d.flight = c.flight := by
  obtain ⟨cm, tm, cg, ecn', cb, hrun, -⟩ := handle_ece_total_frame_spec iR iM eR eM c hwf
  rw [hrun] at h
  obtain rfl := TcpLayerArrive.ok_inj h
  rfl

end TcpLayerTopCloseArriveAckSpec
