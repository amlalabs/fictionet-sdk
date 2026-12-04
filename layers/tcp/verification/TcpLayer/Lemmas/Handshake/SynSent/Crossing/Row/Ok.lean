import TcpLayer.Lemmas.Frame
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Row
import TcpLayer.Lemmas.Close.Arrive.SyncSpec
import TcpLayer.Lemmas.Tier1
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Step
import TcpLayer.Lemmas.Handshake.PreEstRxTrace
import TcpLayer.Lemmas.Data.Runs.Mem
/-! # SYN-SENT: the row a crossing `<SYN>` leaves, through the generic producer

RFC 9293 section 3.10.7.3, SYN-SENT, fourth check: a `<SYN>` without RST and
without ACK moves the connection to SYN-RECEIVED with IRS = SEG.SEQ and
RCV.NXT = SEG.SEQ + 1.

* `agree_crossing_frame`: what `agree` leaves of the row (the settings, the
  cold send state, the receive cold state but for the TS.Recent time, the
  keep-alive and RTT state).
* `crossingChanged`: the row parts the crossing branch changes;
  `crossing_hrow`: the native run keeps every other part.
* `crossingKept`: the fields whose log reads a received `<SYN>` under the
  Agreed it fixes keeps; `crossingNeeds`: what is left to the case, by
  evaluation over the state table (`TcpLayerTopFrame.CrossingStates`).
* `crossing_rowMatchesInc`: the match of the SYN-RECEIVED row from those.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopFrame
open TcpLayerArrive (bind_ok_inv ok_inj)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentCrossingRowOk

/-! ## The native row -/

/-- What `agree` keeps: everything but the Agreed, TS.Recent and its time, the
Karn marker, the congestion state and the cold mask. -/
theorem agree_crossing_frame {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (stamps : Option (U32 × U32)) (sack : fictionet_proto_tcp.segment.Permitted) (shift : U8)
    (h : arrive.Conn.agree bR bM eR eM c mss ws stamps sack shift = ok c') :
    c'.settings = c.settings ∧
    c'.incarnation.send_cold = c.incarnation.send_cold ∧
    c'.incarnation.recv_cold.urgent_signaled = c.incarnation.recv_cold.urgent_signaled ∧
    c'.incarnation.recv_cold.consumed = c.incarnation.recv_cold.consumed ∧
    c'.incarnation.recv_cold.early_fin = c.incarnation.recv_cold.early_fin ∧
    c'.incarnation.has_rx_ack_window = c.incarnation.has_rx_ack_window ∧
    c'.incarnation.last_rx_ack_window = c.incarnation.last_rx_ack_window ∧
    c'.incarnation.probes_unanswered = c.incarnation.probes_unanswered ∧
    c'.incarnation.idle = c.incarnation.idle ∧
    c'.incarnation.last_heard = c.incarnation.last_heard ∧
    c'.incarnation.keep_alive_from = c.incarnation.keep_alive_from ∧
    c'.incarnation.keep_alive_owed = c.incarnation.keep_alive_owed ∧
    c'.incarnation.probe_answered = c.incarnation.probe_answered ∧
    c'.incarnation.outstanding_since = c.incarnation.outstanding_since ∧
    c'.incarnation.rtt = c.incarnation.rtt ∧
    c'.incarnation.retrans = c.incarnation.retrans ∧ c'.cc.cubic = c.cc.cubic ∧
    c'.incarnation.resend = c.incarnation.resend := by
  unfold arrive.Conn.agree at h
  obtain ⟨ours, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨i, i1, s⟩, -, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨b0, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨i2, s1, kr, rc, stamps1⟩, hts, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨b1, -, h⟩ := bind_ok_inv h
  obtain ⟨s2, -, h⟩ := bind_ok_inv h
  obtain ⟨i3, -, h⟩ := bind_ok_inv h
  obtain ⟨b3, -, h⟩ := bind_ok_inv h
  obtain ⟨repair, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨s3, b4⟩, -, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨b5, -, h⟩ := bind_ok_inv h
  obtain ⟨cg, -, h⟩ := bind_ok_inv h
  obtain ⟨cg1, -, h⟩ := bind_ok_inv h
  obtain ⟨mask, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result bR bM eR eM _ c' h
  have hrc : rc.urgent_signaled = c.incarnation.recv_cold.urgent_signaled ∧
      rc.consumed = c.incarnation.recv_cold.consumed ∧
      rc.early_fin = c.incarnation.recv_cold.early_fin := by
    cases b0
    · simp only [Bool.false_eq_true, ↓reduceIte] at hts
      have e := ok_inj hts
      simp only [Prod.mk.injEq] at e
      obtain ⟨-, -, -, e4, -⟩ := e
      subst e4
      exact ⟨rfl, rfl, rfl⟩
    · simp only [↓reduceIte] at hts
      cases stamps with
      | none =>
        have e := ok_inj hts
        simp only [Prod.mk.injEq] at e
        obtain ⟨-, -, -, e4, -⟩ := e
        subst e4
        exact ⟨rfl, rfl, rfl⟩
      | some p =>
        obtain ⟨pv, pe⟩ := p
        have e := ok_inj hts
        simp only [Prod.mk.injEq] at e
        obtain ⟨-, -, -, e4, -⟩ := e
        subst e4
        exact ⟨rfl, rfl, rfl⟩
  exact ⟨rfl, rfl, hrc.1, hrc.2.1, hrc.2.2, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

#print axioms agree_crossing_frame

/-- The parts a crossing `<SYN>` changes: the state, the Agreed (and the
timestamp offer it reads), the send window and SND.NXT, the receive sequence
numbers and TS.Recent, the owed ACK, the congestion state, the Karn marker,
and what `heard` refreshes. -/
def crossingChanged : List Part :=
  [.state, .agreed, .crossing, .sendNext, .sendWindow, .sendWl, .sendMaxWindow,
    .recvNext, .recvEdge, .recvIrs, .recvUrgent, .recvColdUrgent, .recvColdTs,
    .tsRecent, .lastAckSent, .ackOwed, .congestion, .repair, .karn, .lastHeard, .probesUnanswered,
    .keepAliveOwed, .keepAliveFrom, .recvColdLast]

/-- The fields whose log reads a received `<SYN>` under the Agreed it fixes keeps. -/
def crossingKept : List Fld :=
  [.in_names, .not_ended, .not_awaiting_rst, .not_pending_abort, .no_abort_call, .path_room,
    .our_syns_ws, .settings_sync, .settings_reads, .pair_eq, .listening_eq, .state_sync,
    .fin_called_iff, .fin_sent_iff, .urgent_sync, .sent_le_now]

/-- What the case proves itself. -/
def crossingNeeds : List Fld :=
  Fld.all.filter fun f =>
    decide (f ≠ .cubic_sync) && f.Needs crossingChanged [] crossingKept false .SynSent .SynReceived

/-- The fields the case proves. -/
theorem crossingNeeds_eq :
    crossingNeeds =
      [.no_owed_rst, .no_pending_obl, .phase_eq, .syn_recv_passive, .syn_recv_reopened,
        .syn_recv_not_resumed, .syn_recv_listen_carried, .agreed_scaling_sync, .agreed_sack_sync,
        .repair_sack_sync, .live_sync,
        .snd_sync, .unsent_syn_no_syns, .rcv_sync, .rx_ack_window_sync, .rx_urgent_sync,
        .agreed_sync, .ts_sync, .cong_sync, .ecn_sync, .owed_sync, .receive_mss_ok,
        .syn_ack_peer_sync, .ecn_setup_syn_ack, .alive_sync, .ack_allowance_sync,
        .ack_owed_read, .ack_timer_unacked, .retrans_sync, .probe_at_sync, .rto_sync, .retrans_timer_ge_lastSend,
        .last_send_rto, .karn_sync, .sent_before, .written_eq, .send_buf_bytes,
        .recv_buf_bytes, .recv_early_bytes, .early_above_next, .kept_fin_backed,
        .rx_urgent_floor, .crossing_offers, .syn_recv_crossing_offer, .early_fin_below_edge,
        .syn_unacked_syn_acks, .syn_ack_ts_stamps, .syn_ack_ts_offer, .unacked_rx_le,
        .stream_closed, .early_last_newest] := by
  decide

#print axioms crossingNeeds_eq

section
variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-- The match of the SYN-RECEIVED row a crossing `<SYN>` leaves, from the old
match, the parts the run keeps, the record's start and pair, the kept log
reads, and the fields `crossingNeeds` lists. -/
theorem crossing_rowMatchesInc {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (hm : RowMatchesInc lwB lwE l nm row inc)
    (hst : row.state = .SynSent) (hst' : row'.state = .SynReceived)
    (hrow : ∀ p, p ∉ crossingChanged → p.Same row row')
    (hsame : inc'.start = inc.start ∧ inc'.pair = inc.pair)
    (hkept : ∀ f ∈ crossingKept, FieldKept f nm l l' inc inc')
    (hrest : ∀ f ∈ crossingNeeds, f.holds lwB lwE l' nm row' inc') :
    RowMatchesInc lwB lwE l' nm row' inc' := by
  refine rowMatchesInc_step hm crossingChanged hrow hsame [] (fun _ h => absurd h List.not_mem_nil)
    crossingKept hkept false (fun h => absurd h Bool.false_ne_true) ?_
  intro f hf
  by_cases cubic : f = .cubic_sync
  · subst f
    intro _ _ active
    have kept : row'.cc.cubic = row.cc.cubic := hrow .cubic (by decide)
    rw [kept] at active
    have four : HasFourTuple row.state := by rw [hst]; trivial
    have established := (hm.cubic_sync four (by rw [hst]; intro impossible; cases impossible) active).1
    have phased := hm.phase_eq
    unfold phase at phased
    simp only [established, Bool.true_or, ↓reduceIte] at phased
    unfold rowPhase at phased
    rw [hst] at phased
    by_cases sent : row.send.iss.val < row.send.max.val <;> simp [sent] at phased
  · refine hrest f ?_
    rw [crossingNeeds, List.mem_filter]
    refine ⟨Fld.mem_all f, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨cubic, by rwa [hst, hst'] at hf⟩

end

#print axioms crossing_rowMatchesInc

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
    foutst, frtt, fretrans, fepoch, fresend⟩ := fr
  intro p hp
  cases hid : row.incarnation.idle with
  | Off =>
    have e := hoff hid
    subst e
    cases p <;> first
      | exact absurd (by decide) hp
      | (simp only [Part.Same, conn.Conn.state, conn.Conn.ends, conn.Conn.agreed, conn.Conn.ecn,
          conn.Conn.send, conn.Conn.recv, conn.Conn.send_cold, conn.Conn.recv_cold,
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
          conn.Conn.has_rx_ack_window, conn.Conn.last_rx_ack_window, conn.Conn.nagle,
          conn.Conn.user_timeout_ms, conn.Conn.keep_alive_ms, conn.Conn.tos, conn.Conn.hop_limit,
          conn.Conn.offer_timestamps, TcpLayerUser.connSynTimestampOffer, conn.Conn.congestion, conn.Conn.timers, conn.Conn.idle,
          conn.Conn.probes_unanswered, conn.Conn.last_heard, conn.Conn.keep_alive_from,
          conn.Conn.keep_alive_owed, conn.Conn.probe_answered, conn.Conn.outstanding_since,
          conn.Conn.rtt, conn.Conn.karn, conn.Conn.retrans, conn.Conn.opened, conn.Conn.cc] at *
         simp [*])

/-- The crossing keeps the persist probe position. -/
theorem crossing_probe_at {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (clock : U64) (_hnow : row.now.val ≤ clock.val)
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
    after.retrans.probe_at = row.retrans.probe_at := by
  obtain ⟨c1, c2, irs, nxt, wnd, wl2, mask, -, -, -, -, hheard, hagree, -, harr'⟩ :=
    TcpLayerTopHandshakeSynSentCrossingRow.arrive_syn_sent_crossing_spec bR bM eR eM
      { row with now := clock } mss ws sack_perm seg bytes shift v noAck noRst synSet room
      positive hshift
  rw [harr] at harr'
  obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj harr')
  have fr := agree_crossing_frame bR bM eR eM _ _ _ _ _ _ _ hagree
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
    foutst, frtt, fretrans, fepoch, fresend⟩ := fr
  cases hid : row.incarnation.idle with
  | Off =>
    have e := hoff hid
    subst e
    (simp only [Part.Same, conn.Conn.state, conn.Conn.ends, conn.Conn.agreed, conn.Conn.ecn,
          conn.Conn.send, conn.Conn.recv, conn.Conn.send_cold, conn.Conn.recv_cold,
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
    (simp only [Part.Same, conn.Conn.state, conn.Conn.ends, conn.Conn.agreed, conn.Conn.ecn,
          conn.Conn.send, conn.Conn.recv, conn.Conn.send_cold, conn.Conn.recv_cold,
          conn.Conn.has_rx_ack_window, conn.Conn.last_rx_ack_window, conn.Conn.nagle,
          conn.Conn.user_timeout_ms, conn.Conn.keep_alive_ms, conn.Conn.tos, conn.Conn.hop_limit,
          conn.Conn.offer_timestamps, TcpLayerUser.connSynTimestampOffer, conn.Conn.congestion, conn.Conn.timers, conn.Conn.idle,
          conn.Conn.probes_unanswered, conn.Conn.last_heard, conn.Conn.keep_alive_from,
          conn.Conn.keep_alive_owed, conn.Conn.probe_answered, conn.Conn.outstanding_since,
          conn.Conn.rtt, conn.Conn.karn, conn.Conn.retrans, conn.Conn.opened, conn.Conn.cc] at *
     simp [*])

#print axioms crossing_hrow

/-- The crossing keeps the native timer-resend frontier: `heard` and `agree`
keep the send cold state, and the crossing row writes only the crossing marker
of it. -/
theorem crossing_resent_end {B E : Type}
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
    after.send_cold.timer_resent_end = row.send_cold.timer_resent_end := by
  obtain ⟨c1, c2, irs, nxt, wnd, wl2, mask, -, -, -, -, hheard, hagree, -, harr'⟩ :=
    TcpLayerTopHandshakeSynSentCrossingRow.arrive_syn_sent_crossing_spec bR bM eR eM
      { row with now := clock } mss ws sack_perm seg bytes shift v noAck noRst synSet room
      positive hshift
  rw [harr] at harr'
  obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj harr')
  have fr := agree_crossing_frame bR bM eR eM _ _ _ _ _ _ _ hagree
  obtain ⟨d, hd, hoff, hon⟩ := TcpLayerTopCloseArriveSyncSpec.heard_spec bR bM eR eM
    { ({ row with now := clock } : conn.Conn B E) with owes := true } clock
  rw [hheard] at hd
  obtain rfl := ok_inj hd
  obtain ⟨-, fsend_cold, -⟩ := fr
  cases hid : row.incarnation.idle with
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

#print axioms crossing_resent_end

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

/-- The crossing keeps the persist deadline: `heard` re-arms only the idle timer and `agree`
and the crossing row write no timer. -/
theorem crossing_persist {B E : Type}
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
    after.timers.persist = row.timers.persist := by
  obtain ⟨c1, c2, irs, nxt, wnd, wl2, mask, -, -, -, -, hheard, hagree, -, harr'⟩ :=
    TcpLayerTopHandshakeSynSentCrossingRow.arrive_syn_sent_crossing_spec bR bM eR eM
      { row with now := clock } mss ws sack_perm seg bytes shift v noAck noRst synSet room
      positive hshift
  rw [harr] at harr'
  obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj harr')
  have fr := agree_crossing_frame bR bM eR eM _ _ _ _ _ _ _ hagree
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
  cases hid : row.incarnation.idle with
  | Off =>
    have e := hoff hid
    subst e
    simp only [conn.Conn.timers] at *
    simp [*]
  | On =>
    obtain ⟨tm, e, -, -, -, hper, -⟩ := hon hid
    subst e
    simp only [conn.Conn.timers] at *
    simp [*]

#print axioms crossing_persist

/-- `agree` keeps the resend owed. -/
theorem agree_resend {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (stamps : Option (U32 × U32)) (sack : fictionet_proto_tcp.segment.Permitted) (shift : U8)
    (h : arrive.Conn.agree bR bM eR eM c mss ws stamps sack shift = ok c') :
    c'.incarnation.resend = c.incarnation.resend := by
  unfold arrive.Conn.agree at h
  obtain ⟨ours, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨i, i1, s⟩, -, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨b0, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨i2, s1, kr, rc, stamps1⟩, hts, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨b1, -, h⟩ := bind_ok_inv h
  obtain ⟨s2, -, h⟩ := bind_ok_inv h
  obtain ⟨i3, -, h⟩ := bind_ok_inv h
  obtain ⟨b3, -, h⟩ := bind_ok_inv h
  obtain ⟨repair, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨s3, b4⟩, -, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨b5, -, h⟩ := bind_ok_inv h
  obtain ⟨cg, -, h⟩ := bind_ok_inv h
  obtain ⟨cg1, -, h⟩ := bind_ok_inv h
  obtain ⟨mask, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result bR bM eR eM _ c' h
  rfl

/-- The crossing keeps the resend owed: `heard` and `agree` keep it, and the crossing row does
not write it. -/
theorem crossing_resend {B E : Type}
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
    after.incarnation.resend = row.incarnation.resend := by
  obtain ⟨c1, c2, irs, nxt, wnd, wl2, mask, -, -, -, -, hheard, hagree, -, harr'⟩ :=
    TcpLayerTopHandshakeSynSentCrossingRow.arrive_syn_sent_crossing_spec bR bM eR eM
      { row with now := clock } mss ws sack_perm seg bytes shift v noAck noRst synSet room
      positive hshift
  rw [harr] at harr'
  obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj harr')
  have fres := agree_resend bR bM eR eM _ _ _ _ _ _ _ hagree
  obtain ⟨d, hd, hoff, hon⟩ := TcpLayerTopCloseArriveSyncSpec.heard_spec bR bM eR eM
    { ({ row with now := clock } : conn.Conn B E) with owes := true } clock
  rw [hheard] at hd
  obtain rfl := ok_inj hd
  cases hid : row.incarnation.idle with
  | Off =>
    have e := hoff hid
    subst e
    simp [*]
  | On =>
    obtain ⟨tm, e, -⟩ := hon hid
    subst e
    simp [*]

#print axioms crossing_resend

/-- The crossing sets `first_syn_ack` Owed when our SYN has gone and keeps it otherwise: `heard`
and `agree` keep the send sequence and `send_cold`. -/
theorem crossing_first_syn_ack {B E : Type}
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
    after.incarnation.send_cold.first_syn_ack =
      if row.incarnation.send.iss < row.incarnation.send.max then .Owed
      else row.incarnation.send_cold.first_syn_ack := by
  obtain ⟨c1, c2, irs, nxt, wnd, wl2, mask, -, -, -, -, hheard, hagree, -, harr'⟩ :=
    TcpLayerTopHandshakeSynSentCrossingRow.arrive_syn_sent_crossing_spec bR bM eR eM
      { row with now := clock } mss ws sack_perm seg bytes shift v noAck noRst synSet room
      positive hshift
  rw [harr] at harr'
  obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj harr')
  have hsc : c2.incarnation.send_cold = c1.incarnation.send_cold :=
    (agree_crossing_frame bR bM eR eM _ _ _ _ _ _ _ hagree).2.1
  obtain ⟨c2', ha, -, -, -, -, -, -, -, -, -, -, -, -, -, hsnd2, -⟩ :=
    TcpLayerTopHandshakeConnOps.agree_spec bR bM eR eM
      { c1 with
        incarnation :=
          { c1.incarnation with
            last_ack_sent := nxt
            recv := { c1.incarnation.recv with next := nxt, edge := nxt, irs := irs, urgent := nxt }
            recv_cold := { c1.incarnation.recv_cold with consumed := nxt } } }
      mss ws seg.stamps sack_perm shift hshift
  have hs : c2'.incarnation.send = c1.incarnation.send := hsnd2
  rw [hagree] at ha
  obtain rfl := ok_inj ha
  dsimp only
  rw [hs, hsc]
  obtain ⟨d, hd, hoff, hon⟩ := TcpLayerTopCloseArriveSyncSpec.heard_spec bR bM eR eM
    { ({ row with now := clock } : conn.Conn B E) with owes := true } clock
  rw [hheard] at hd
  obtain rfl := ok_inj hd
  cases hid : row.incarnation.idle with
  | Off => rw [hoff hid]
  | On =>
    obtain ⟨tm, e, -⟩ := hon hid
    rw [e]

#print axioms crossing_first_syn_ack

/-! ## The kept log reads -/

open TcpLayerTopHandshakeSynSentAgreedBase (NoProc receiveState_none_of_noProc)
open TcpLayerTopHandshakeSynSentCrossingStep (crossingInc crossingInc_entries crossingInc_proto)

/-- The fields `crossingKept` lists hold of the record after the crossing
`<SYN>` (read under the Agreed `a'` it fixes) for every row they held of
before. Named: the peer's FIN after the SYN is not closing us
(`hclose`) and the acknowledged stream offset is kept (`hoff`). -/
theorem crossing_fieldKept {nm : Nat} {l es : List (CallsEv Msg)} {inc : Inc Msg} {a' : Agreed}
    {x : Rx} {m : RecvMore}
    (hnp : NoProc inc.proto)
    (hact : x.d.action = .process)
    (hlisten : listens inc.log = false)
    (hfin : ourFinSeq inc.proto = none)
    (hclose : peerFinSeq a' (inc.proto ++ [.received x]) = none ∨
      activeClose a' (inc.proto ++ [.received x]) = false)
    (hoff : ackedStreamOffset a' (inc.proto ++ [.received x]) =
      ackedStreamOffset inc.agreed inc.proto) :
    ∀ f ∈ crossingKept, FieldKept f nm l (l ++ es) inc (crossingInc inc a' x m) := by
  have hagreed : (crossingInc inc a' x m).agreed = a' := rfl
  have hstart : (crossingInc inc a' x m).start = inc.start := rfl
  have hfa : ∀ (b : Agreed) (p : List Event), ourFinSeq p = none → ourFinAcked b p = false := by
    intro b p hp
    unfold ourFinAcked
    rw [hp]
  have hfs : ourFinSeq (inc.proto ++ [.received x]) = ourFinSeq inc.proto := by
    unfold ourFinSeq
    rw [TcpLayerTopHandshakePreEstRxTrace.txs_snoc_rx]
  have hfin' : ourFinSeq (inc.proto ++ [.received x]) = none := hfs.trans hfin
  have hpf : peerFinSeq inc.agreed inc.proto = none := by
    unfold peerFinSeq
    rw [receiveState_none_of_noProc _ _ hnp]
    rfl
  have htw : timeWait a' (inc.proto ++ [.received x]) = timeWait inc.agreed inc.proto := by
    unfold timeWait
    rw [hfa _ _ hfin', hfa _ _ hfin]
    simp
  have hcl : closing a' (inc.proto ++ [.received x]) = closing inc.agreed inc.proto := by
    unfold closing
    rw [hpf]
    rcases hclose with hc | hc <;> rw [hc] <;> simp
  have hla : lastAck a' (inc.proto ++ [.received x]) = lastAck inc.agreed inc.proto := by
    unfold lastAck
    rw [hfin', hfin]
    simp
  have hfk : ourFinAcked a' (inc.proto ++ [.received x]) = ourFinAcked inc.agreed inc.proto := by
    rw [hfa _ _ hfin', hfa _ _ hfin]
  have hlc : ∀ {α : Type} (f : UserCall → Option α),
      lastCall (entries inc.log ++ [.received x m]) f = lastCall (entries inc.log) f :=
    fun f => TcpLayerTopHandshakePreEstRxTrace.lastCall_snoc_rx _ x m f
  have hfalse : ∀ tr : List (Entry Msg),
      (∀ {α : Type} (f : UserCall → Option α), lastCall tr f = lastCall (entries inc.log) f) →
      listening tr = false := by
    intro tr htr
    cases hv : listening tr
    · rfl
    · unfold listening at hv
      rw [htr] at hv
      simp only [Bool.and_eq_true] at hv
      have h2 : listens inc.log = true := hv.1.1.1
      rw [hlisten] at h2
      cases h2
  intro f hf
  simp only [crossingKept, List.mem_cons, List.not_mem_nil, or_false] at hf
  intro Bf Rn bR bM eR eM lwB lwE row h
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · -- in_names
    simp only [Fld.holds] at h ⊢
    rw [toHostLog_append, TcpLayerTopHandshakeHostLog.names_append]
    exact List.mem_append_left _ h
  · -- not_ended
    simp only [Fld.holds] at h ⊢
    rw [crossingInc_proto, TcpLayerTopHandshakePreEstRxTrace.ended_snoc_rx, h, hact]
    rfl
  · -- not_awaiting_rst
    simp only [Fld.holds] at h ⊢
    rw [crossingInc_proto, TcpLayerTopHandshakePreEstRxTrace.awaitingRstClose_snoc_rx, hact]
    rfl
  · -- not_pending_abort
    simp only [Fld.holds] at h ⊢
    rw [crossingInc_proto, hagreed]
    exact TcpLayerTopHandshakePreEstRxTrace.pendingAbort_snoc_rx a' _ x
  · -- no_abort_call
    simp only [Fld.holds] at h ⊢
    rw [crossingInc_entries, List.any_append]
    simp [h, TcpProtoSpec.Entry.abortCall]
  · -- path_room
    simp only [Fld.holds] at h ⊢
    rw [crossingInc_proto]
    intro e he t n hen
    rcases List.mem_append.mp he with he | he
    · exact h e he t n hen
    · simp only [List.mem_singleton] at he
      subst he
      rcases hen with h1 | h1 <;> cases h1
  · -- our_syns_ws
    simp only [Fld.holds] at h ⊢
    rw [crossingInc_proto, TcpLayerTopHandshakePreEstRxTrace.ourSyns_snoc_rx]
    intro hc
    refine h ?_
    simp only [crossingSyns, TcpLayerTopHandshakePreEstRxTrace.ourSyns_snoc_rx,
      TcpLayerTopHandshakePreEstRxTrace.rxs_snoc_rx, List.any_append, Bool.and_eq_false_iff,
      Bool.or_eq_false_iff] at hc ⊢
    rcases hc with hc | ⟨hc, -⟩
    · exact Or.inl hc
    · exact Or.inr hc
  · -- settings_sync
    simpa only [Fld.holds, crossingInc_entries, nagleOn, cubicOn, r2Now, userTimeoutNow,
      keepAliveNow, reportsOn, diffservNow, ttlNow, settingsNow, Settings.read, hlc,
      openedPassively] using h
  · -- settings_reads
    simpa only [Fld.holds, crossingInc_entries, hstart, tsOfferSetting, challengeLimitNow,
      challengeIntervalNow, settingsNow, Settings.read, hlc] using h
  · -- pair_eq
    exact h
  · -- listening_eq
    simp only [Fld.holds] at h ⊢
    rw [crossingInc_entries, hfalse _ hlc, ← h, hfalse _ (fun _ => rfl)]
  · -- state_sync
    simp only [Fld.holds] at h ⊢
    rw [hagreed, crossingInc_proto, htw, hcl, hla, hfk]
    exact h
  · -- fin_called_iff
    simp only [Fld.holds] at h ⊢
    rw [crossingInc_entries, List.any_append]
    simpa [TcpProtoSpec.Entry.closeCall] using h
  · -- fin_sent_iff
    simp only [Fld.holds] at h ⊢
    rw [crossingInc_proto, hfs]
    exact h
  · -- urgent_sync
    simp only [Fld.holds] at h ⊢
    rw [crossingInc_entries, TcpLayerTopHandshakeSynSentDropSpec.urgentEndOffset_snoc_rx, hagreed,
      crossingInc_proto, hoff]
    exact h
  · -- sent_le_now
    simpa only [Fld.holds, crossingInc_proto, TcpLayerTopHandshakePreEstRxTrace.bytesSent_snoc_rx]
      using h

#print axioms crossing_fieldKept

/-! ## Fields of `crossingNeeds` the row alone settles -/

section
variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row' : conn.Conn Bf Rn} {inc' : Inc Msg}

/-- The SYN was sent (SND.MAX > ISS), so `unsent_syn_no_syns` says nothing. -/
theorem crossing_unsent_syn_no_syns (hsent : row'.send.iss.val < row'.send.max.val) :
    Fld.unsent_syn_no_syns.holds lwB lwE l nm row' inc' := by
  simp only [Fld.holds]
  intro _ hmx
  omega

/-- Our MSS is the IPv4 or IPv6 one `agree` sets (RFC 9293 section 3.7.1). -/
theorem crossing_receive_mss_ok
    (h : row'.agreed.receive_mss = conn.MSS_V4 ∨ row'.agreed.receive_mss = conn.MSS_V6) :
    Fld.receive_mss_ok.holds lwB lwE l nm row' inc' := by
  simp only [Fld.holds]
  intro _
  have hle : row'.agreed.receive_mss.val ≤ 1460 := by
    rcases h with h | h <;> rw [h] <;> simp [conn.MSS_V4, conn.MSS_V6]
  omega

/-- No out-of-order runs: a SYN-SENT row holds none (`pre_sync_clean`) and the
crossing branch keeps them. -/
theorem crossing_early_above_next (h0 : row'.early.len = 0#usize) :
    Fld.early_above_next.holds lwB lwE l nm row' inc' := by
  simp only [Fld.holds]
  intro _ r hr
  rw [h0, TcpLayerTopDataRunsMem.boardOf_zero] at hr
  cases hr

theorem crossing_recv_early_bytes (h0 : row'.early.len = 0#usize) :
    Fld.recv_early_bytes.holds lwB lwE l nm row' inc' := by
  simp only [Fld.holds]
  intro _ _ r hr
  rw [h0, TcpLayerTopDataRunsMem.boardOf_zero] at hr
  cases hr

/-- The SYN-RECEIVED-only fields of an active open's row (opened actively, not
from TIME-WAIT) whose record starts fresh or from LISTEN and has no passive
OPEN. -/
theorem crossing_syn_recv_fields (hopen : row'.opened = conn.Opened.Active)
    (htw : row'.reopen.from_tw = false)
    (hpass : TcpProtoSpec.passiveOpen inc'.proto = false)
    (hstart : inc'.start = .fresh ∨ inc'.start = .listen) :
    Fld.syn_recv_passive.holds lwB lwE l nm row' inc' ∧
    Fld.syn_recv_reopened.holds lwB lwE l nm row' inc' ∧
    Fld.syn_recv_not_resumed.holds lwB lwE l nm row' inc' ∧
    Fld.syn_recv_listen_carried.holds lwB lwE l nm row' inc' := by
  simp only [Fld.holds]
  refine ⟨fun _ => ?_, fun _ hr => ?_, fun _ => ?_, fun _ hp => ?_⟩
  · rw [hpass, hopen, htw]
    simp
  · rcases hstart with h | h <;> rw [h] at hr <;> cases hr
  · rcases hstart with h | h <;> rw [h] <;> rfl
  · rw [hopen] at hp
    cases hp

end

#print axioms crossing_unsent_syn_no_syns
#print axioms crossing_receive_mss_ok
#print axioms crossing_early_above_next
#print axioms crossing_recv_early_bytes
#print axioms crossing_syn_recv_fields

end TcpLayerTopHandshakeSynSentCrossingRowOk
