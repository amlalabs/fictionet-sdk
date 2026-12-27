import TcpLayer.Lemmas.Handshake.SynSent.Crossing.ProcRow.CrossingNative

/-! # SYN-SENT crossing `<SYN>` keeps the flight table

`arrive_syn_sent` on a `<SYN>` without ACK (simultaneous open, RFC 9293
section 3.10.7.3) runs `heard`, `agree` and the SYN-RECEIVED settings; none
of them touches `flight`, so the row keeps its table. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynSentCrossingProcRow

theorem crossing_native_flight {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (clock : U64) (mss : Option U16) (ws : Option U8)
    (sack_perm : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (bytes : Slice U8) (shift : U8) (v : U64)
    (noAck : ((seg.flags &&& arrive.ACK) != 0#u8) = false)
    (noRst : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (synSet : ((seg.flags &&& arrive.SYN) != 0#u8) = true)
    (room : arrive.Conn.send_mss_for bR bM eR eM { row with now := clock, owes := true } mss
      (core.option.Option.is_some seg.stamps) = ok v)
    (positive : v ≠ 0#u64) (hshift : shift.val ≤ 14)
    (hst : row.incarnation.state = .SynSent) (after : conn.Conn B E)
    (harr : arrive.Conn.arrive_syn_sent bR bM eR eM { row with now := clock } mss ws sack_perm
      seg bytes shift = ok (.None, after)) :
    after.flight = row.flight ∧ after.send_cold.iw_sent = row.send_cold.iw_sent := by
  obtain ⟨c1, c2, irs, nxt, wnd, wl2, mask, _, _, _, _, hheard, hagree, _, _, _, _, hrun⟩ :=
    TcpLayerTopHandshakeSynSentCrossingRow.arrive_syn_sent_crossing_spec bR bM eR eM
      { row with now := clock } mss ws sack_perm seg bytes shift v noAck noRst synSet room positive hshift
      (TcpLayerTopHandshakeSynSentCrossingRow.crossing_reads_window bR bM eR eM
        noAck noRst synSet room positive hshift harr)
  rw [harr] at hrun
  have hafter := (Prod.mk.inj (TcpLayerArrive.ok_inj hrun)).2
  have hframe := TcpLayerArrive.heard_frame bR bM eR eM _ _ _ hheard
  have hc1st : c1.incarnation.state = .SynSent := hframe.2.1.trans hst
  obtain ⟨_ours, _smss, _cg, _mask2, -, -, -, hc2, -⟩ :=
    TcpLayerTopHandshakeSynSentEstFacts.agree_synSent_shape bR bM eR eM _ mss ws seg.stamps
      sack_perm shift c2 _ (by exact hc1st) rfl hagree
  subst hc2
  obtain ⟨d, hd, hoffH, honH⟩ := TcpLayerTopCloseArriveSyncSpec.heard_spec bR bM eR eM
    { ({ row with now := clock } : conn.Conn B E) with owes := true } clock
  rw [hheard] at hd
  have hcd := TcpLayerArrive.ok_inj hd
  subst d
  cases hid : row.incarnation.idle with
  | Off =>
    have e := hoffH hid
    subst e
    subst hafter
    exact ⟨rfl, rfl⟩
  | On =>
    obtain ⟨tm, e, -⟩ := honH hid
    subst e
    subst hafter
    exact ⟨rfl, rfl⟩

end TcpLayerTopHandshakeSynSentCrossingProcRow
