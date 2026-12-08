import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Handshake.Conn.Ops.AcceptSynFullSpec
import TcpLayer.Lemmas.Handshake.Conn.Ops.AcceptSynSpec
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Row
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Row.Ok.CrossingProbeAt
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopFrame
open TcpLayerArrive (bind_ok_inv ok_inj)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentCrossingRowOk

private theorem agree_invalid_ack_at {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (stamps : Option (U32 × U32)) (sack : fictionet_proto_tcp.segment.Permitted) (shift : U8)
    (h : arrive.Conn.agree bR bM eR eM c mss ws stamps sack shift = ok c') :
    c'.incarnation.recv_cold.invalid_ack_at = c.incarnation.recv_cold.invalid_ack_at := by
  unfold arrive.Conn.agree at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _, _⟩, -, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨b0, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _, _, rc, _⟩, hts, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  iterate 5 (obtain ⟨_, -, h⟩ := bind_ok_inv h)
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  iterate 3 (obtain ⟨_, -, h⟩ := bind_ok_inv h)
  obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result bR bM eR eM _ c' h
  cases b0
  · simp only [Bool.false_eq_true, ↓reduceIte] at hts
    obtain ⟨-, -, -, e4, -⟩ := by simpa only [Prod.mk.injEq] using ok_inj hts
    subst e4; rfl
  · simp only [↓reduceIte] at hts
    cases stamps with
    | none =>
      obtain ⟨-, -, -, e4, -⟩ := by simpa only [Prod.mk.injEq] using ok_inj hts
      subst e4; rfl
    | some p =>
      obtain ⟨_, _⟩ := p
      obtain ⟨-, -, -, e4, -⟩ := by simpa only [Prod.mk.injEq] using ok_inj hts
      subst e4; rfl

/-- The native crossing run keeps every part of the SYN-SENT row outside
`crossingChanged` (the run is on the row at the arrival clock, no earlier
than the row's). -/
theorem crossing_hrow {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (clock : U64) (hnow : row.now.val ≤ clock.val)
    (mss : Option U16) (ws : Option U8)
    (sack_perm : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (bytes : Slice U8) (shift : U8) (v : U64)
    (noAck : ((seg.flags &&& arrive.ACK) != 0#u8) = false)
    (noRst : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (synSet : ((seg.flags &&& arrive.SYN) != 0#u8) = true)
    (room : arrive.Conn.send_mss_for bR bM eR eM { row with now := clock, owes := true } mss
      (core.option.Option.is_some seg.stamps) = ok v)
    (positive : v ≠ 0#u64) (hshift : shift.val ≤ 14) (after : conn.Conn B E)
    (harr : arrive.Conn.arrive_syn_sent bR bM eR eM { row with now := clock } mss ws sack_perm
      seg bytes shift = ok (.None, after)) :
    ∀ p, p ∉ crossingChanged → p.Same row after := by
  obtain ⟨c1, c2, irs, nxt, wnd, wl2, mask, -, -, -, -, hheard, hagree, -, harr'⟩ :=
    TcpLayerTopHandshakeSynSentCrossingRow.arrive_syn_sent_crossing_spec bR bM eR eM
      { row with now := clock } mss ws sack_perm seg bytes shift v noAck noRst synSet room
      positive hshift
  rw [harr] at harr'
  obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj harr')
  have fr := agree_crossing_frame bR bM eR eM _ _ _ _ _ _ _ hagree
  have finv := agree_invalid_ack_at bR bM eR eM _ _ _ _ _ _ _ hagree
  obtain ⟨c2', ha, -, -, hends2, hbnd2, hop2, hre2, hnow2, -, -, -, -, -, -, hsnd2, hrcv2, -,
      htm2, -, hecn2, -, -, -, -, -, -, -, -, hsb2, hrb2, hearly2⟩ :=
    TcpLayerTopHandshakeConnOps.agree_spec bR bM eR eM
      { c1 with
        incarnation :=
          { c1.incarnation with
            last_ack_sent := nxt
            recv := { c1.incarnation.recv with next := nxt, edge := nxt, irs := irs, urgent := nxt }
            recv_cold := { c1.incarnation.recv_cold with consumed := nxt } } }
      mss ws seg.stamps sack_perm shift hshift
  rw [hagree] at ha
  obtain rfl := ok_inj ha
  obtain ⟨d, hd, hoff, hon⟩ := TcpLayerTopCloseArriveSyncSpec.heard_spec bR bM eR eM
    { ({ row with now := clock } : conn.Conn B E) with owes := true } clock
  rw [hheard] at hd
  obtain rfl := ok_inj hd
  obtain ⟨fsettings, fsend_cold, furg, -, ffin, fhas, flast, fprobes, fidle, -, -, -, fanswered,
    foutst, frtt, fretrans, fepoch, fresend, owner⟩ := fr
  intro p hp
  cases hid : row.incarnation.idle with
  | Off =>
    have e := hoff hid
    subst e
    cases p <;> first
      | exact absurd (by decide) hp
      | (simp only [Part.Same, conn.Conn.state, conn.Conn.ends, conn.Conn.agreed, conn.Conn.ecn,
          conn.Conn.send, conn.Conn.recv, conn.Conn.send_cold, conn.Conn.recv_cold,
          conn.Conn.orphaned, conn.Conn.settings,
          conn.Conn.has_rx_ack_window, conn.Conn.last_rx_ack_window, conn.Conn.nagle,
          conn.Conn.user_timeout_ms, conn.Conn.keep_alive_ms, conn.Conn.tos, conn.Conn.hop_limit,
          conn.Conn.offer_timestamps, TcpLayerUser.connSynTimestampOffer, conn.Conn.congestion, conn.Conn.timers, conn.Conn.idle,
          conn.Conn.probes_unanswered, conn.Conn.last_heard, conn.Conn.keep_alive_from,
          conn.Conn.keep_alive_owed, conn.Conn.probe_answered, conn.Conn.outstanding_since,
          conn.Conn.rtt, conn.Conn.karn, conn.Conn.retrans, conn.Conn.opened, conn.Conn.cc] at *
         simp [*])
  | On =>
    obtain ⟨tm, e, htr, hta, -, -, -, -⟩ := hon hid
    subst e
    cases p <;> first
      | exact absurd (by decide) hp
      | (simp only [Part.Same, conn.Conn.state, conn.Conn.ends, conn.Conn.agreed, conn.Conn.ecn,
          conn.Conn.send, conn.Conn.recv, conn.Conn.send_cold, conn.Conn.recv_cold,
          conn.Conn.orphaned, conn.Conn.settings,
          conn.Conn.has_rx_ack_window, conn.Conn.last_rx_ack_window, conn.Conn.nagle,
          conn.Conn.user_timeout_ms, conn.Conn.keep_alive_ms, conn.Conn.tos, conn.Conn.hop_limit,
          conn.Conn.offer_timestamps, TcpLayerUser.connSynTimestampOffer, conn.Conn.congestion, conn.Conn.timers, conn.Conn.idle,
          conn.Conn.probes_unanswered, conn.Conn.last_heard, conn.Conn.keep_alive_from,
          conn.Conn.keep_alive_owed, conn.Conn.probe_answered, conn.Conn.outstanding_since,
          conn.Conn.rtt, conn.Conn.karn, conn.Conn.retrans, conn.Conn.opened, conn.Conn.cc] at *
         simp [*])

#print axioms crossing_hrow

/-- The crossing keeps the Limited Transmit credit and its `COLD_LIMITED` bit: `heard` keeps
both, `agree` keeps the send cold state and the bit, and the crossing row writes only the
crossing marker of the send cold state and refreshes the mask. -/
theorem crossing_limited_kept {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (clock : U64)
    (mss : Option U16) (ws : Option U8)
    (sack_perm : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (bytes : Slice U8) (shift : U8) (v : U64)
    (noAck : ((seg.flags &&& arrive.ACK) != 0#u8) = false)
    (noRst : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (synSet : ((seg.flags &&& arrive.SYN) != 0#u8) = true)
    (room : arrive.Conn.send_mss_for bR bM eR eM { row with now := clock, owes := true } mss
      (core.option.Option.is_some seg.stamps) = ok v)
    (positive : v ≠ 0#u64) (hshift : shift.val ≤ 14) (after : conn.Conn B E)
    (harr : arrive.Conn.arrive_syn_sent bR bM eR eM { row with now := clock } mss ws sack_perm
      seg bytes shift = ok (.None, after)) :
    after.send_cold.limited_credit = row.send_cold.limited_credit ∧
    after.cold_mask.val &&& conn.COLD_LIMITED.val = row.cold_mask.val &&& conn.COLD_LIMITED.val := by
  obtain ⟨c1, c2, irs, nxt, wnd, wl2, mask, -, -, -, -, hheard, hagree, ⟨-, hlim⟩, harr'⟩ :=
    TcpLayerTopHandshakeSynSentCrossingRow.arrive_syn_sent_crossing_spec bR bM eR eM
      { row with now := clock } mss ws sack_perm seg bytes shift v noAck noRst synSet room
      positive hshift
  rw [harr] at harr'
  obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj harr')
  have fr := agree_crossing_frame bR bM eR eM _ _ _ _ _ _ _ hagree
  obtain ⟨c2', ⟨ha, -⟩, -, -, -, -, agreeLim, -⟩ :=
    TcpLayerTopHandshakeConnOps.agree_full_spec bR bM eR eM
      { c1 with
        incarnation :=
          { c1.incarnation with
            last_ack_sent := nxt
            recv := { c1.incarnation.recv with next := nxt, edge := nxt, irs := irs, urgent := nxt }
            recv_cold := { c1.incarnation.recv_cold with consumed := nxt } } }
      mss ws seg.stamps sack_perm shift hshift
  rw [hagree] at ha
  obtain rfl := ok_inj ha
  obtain ⟨d, hd, hoff, hon⟩ := TcpLayerTopCloseArriveSyncSpec.heard_spec bR bM eR eM
    { ({ row with now := clock } : conn.Conn B E) with owes := true } clock
  rw [hheard] at hd
  obtain rfl := ok_inj hd
  obtain ⟨-, fsend_cold, -⟩ := fr
  have bit : mask.val &&& conn.COLD_LIMITED.val = c1.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val :=
    hlim.trans agreeLim
  refine ⟨?_, bit.trans ?_⟩
  · cases hid : row.incarnation.idle with
    | Off =>
      have e := hoff hid
      subst e
      simp only [conn.Conn.send_cold] at *
      simp [*]
    | On =>
      obtain ⟨tm, e, -⟩ := hon hid
      subst e
      simp only [conn.Conn.send_cold] at *
      simp [*]
  · cases hid : row.incarnation.idle with
    | Off =>
      have e := hoff hid
      subst e
      rfl
    | On =>
      obtain ⟨tm, e, -⟩ := hon hid
      subst e
      rfl

#print axioms crossing_limited_kept

end TcpLayerTopHandshakeSynSentCrossingRowOk
