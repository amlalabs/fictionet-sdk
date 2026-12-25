import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.Stage
import TcpLayer.Lemmas.Data.Proc.Snd.ConnectionLiveSnocProcessOpen
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Frame.RowBoundsOfRowsInv
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Scoreboard

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoHost
open TcpLayerArrive (ok_inj)

/-! # TcpLayerTopDataGeneralGoHost: the RowMatchesInc fields of the slice -/

variable {M Bf Rn Rw Ow : Type}

open TcpLayerTopDataGeneralGo (receiveSettings) in
open TcpLayerTopDataGeneralGoLog (procInc) in
open TcpLayerTopFrame (Fld) in
theorem received_settings_field
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c' : conn.Conn Bf Rn}
    {inc : Inc Msg} {x : Rx} {m : RecvMore}
    (hmatch : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm c inc)
    (hact : x.d.action = .process) (hno_syn : x.seg.header.flags.syn = false)
    (hsame : receiveSettings c' = receiveSettings c) :
    Fld.holds deviceMtu (bufLaw laws) (runsLaw laws) l' nm' c' (procInc inc [Entry.received x m])
      .settings_sync := by
  simp only [receiveSettings, Prod.mk.injEq] at hsame
  obtain ⟨hn, halg, hr2, hu, hk, hrep, htos, hhop, hopen⟩ := hsame
  obtain ⟨ln, lalg, lr2, lu, lk, lrep, ltos, lhop, lopen, _⟩ :=
    TcpLayerTopDataProcSnd.settings_observers_snoc_process_open inc.agreed tcpEndpointConfig
      (entries inc.log) x m hact hno_syn hmatch.not_ended
  dsimp only [Fld.holds]
  rw [TcpLayerTopDataGeneralGoLog.procInc_entries, ln, lalg, lr2, lu, lk, lrep, ltos, lhop, lopen,
    hn, halg, hr2, hu, hk, hrep, htos, hhop, hopen]
  exact hmatch.settings_sync

/-- The row parts a same-ACK receive run on an ESTABLISHED row may change
(`go_slice_match_fields`): every part but the state, the ends, the clock, the Agreed, ISS,
SND.MAX, the send FIN, the user settings and the repair flag. -/
def goSliceChanged : List TcpLayerTopFrame.Part :=
  [.bound, .opened, .reopenFromTw, .offerTs, .ecnEnabled, .ecnState, .sendUna, .sendNext,
    .sendWindow, .sendTaken, .sendEdge, .sendWl, .sendMaxWindow, .sendBuffer, .recvNext, .recvEdge, .recvIrs, .recvFin,
    .recvBuffer, .recvEarly, .recvUrgent, .recvUnack, .recvColdUrgent, .recvColdTs, .recvColdFin,
    .sendColdTs, .sendColdLoss, .sendColdUrgent, .rxAckWindow, .tsRecent, .lastAckSent, .ackOwed,
    .nagle, .userTimeoutMs, .keepAliveMs, .tos, .hopLimit, .retransState, .congestion, .cubic,
    .timersAck, .timersRetransmit, .probesUnanswered, .idle, .lastHeard, .keepAliveFrom,
    .keepAliveOwed, .probeAnswered, .outstandingSince, .rtt, .karn, .crossing, .resend, .recvColdLast,
    .recvColdInvalidAck]

/-- The groups of log observers a same-ACK receive keeps: the record names and the bytes
sent. -/
def goSliceKept : List TcpLayerTopFrame.Obs := [.names, .bytesSent]

open TcpLayerTopFrame in
/-- One field of the frame theorem (`rowMatchesInc_frame`): a field that reads no changed part
and only kept groups of log observers holds for the new row against the extended log. -/
theorem holds_of_untouched {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    {sfx : List (Ev Msg)} (f : Fld)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc) (hb : HasFourTuple row.state → RowBounds row)
    (changed : List Part) (hrow : ∀ p, p ∉ changed → p.Same row row')
    (kept : List Obs) (hlog : ∀ o ∈ kept, o.Kept deviceMtu nm l inc l' sfx)
    (ht : f.Touched changed kept = false) :
    f.holds deviceMtu lwB lwE l' nm row' (Inc.appendOwn inc sfx) :=
  f.row_frame (fun p hp => hrow p (Fld.untouched_row ht p hp))
    (f.log_frame hm hb (fun o ho => hlog o (Fld.untouched_log ht o ho)) (rowMatchesInc_field hm f))

#print axioms holds_of_untouched

/-- The parts a same-ACK receive run keeps (`goSliceChanged`), from the run's equalities. -/
theorem goSlice_parts_same {Bf Rn : Type} {c c' : conn.Conn Bf Rn}
    (st : c'.state = c.state) (ends : c'.ends = c.ends) (now : c'.now = c.now)
    (agr : c'.agreed = c.agreed) (iss : c'.send.iss = c.send.iss) (max : c'.send.max = c.send.max)
    (fin : c'.send.fin = c.send.fin) (settings : c'.settings = c.settings)
    (owner : c'.orphaned = c.orphaned)
    (repair : c'.congestion.repair = c.congestion.repair)
    (probeAt : c'.retrans.probe_at = c.retrans.probe_at)
    (lport : c'.listener_port = c.listener_port)
    (ended : c'.incarnation.ended = c.incarnation.ended) :
    ∀ p, p ∉ goSliceChanged → p.Same c c' := by
  intro p hp
  cases p
  all_goals first
    | exact (hp (by decide)).elim
    | simp only [TcpLayerTopFrame.Part.Same, st, ends, now, agr, iss, max, fin, settings, repair,
        probeAt, owner, lport, ended, Nat.le_refl, and_self]

#print axioms goSlice_parts_same

open TcpLayerTopFrame (Fld) in
/-- Every field of `RowMatchesInc` the frame touches for `go_slice_match_fields` is one of these. -/
theorem goSlice_fld_exhaust (f : Fld)
    (htouched : f.Touched goSliceChanged goSliceKept = true)
    (h0 : f ≠ .ts_sync) (h1 : f ≠ .ack_timer_unacked) (h2 : f ≠ .snd_sync)
    (h2e : f ≠ .edge_sync)
    (h3 : f ≠ .no_pending_obl) (h4 : f ≠ .cong_sync) (h5 : f ≠ .ecn_sync) (h6 : f ≠ .owed_sync)
    (h7 : f ≠ .alive_sync) (h8 : f ≠ .ack_allowance_sync) (h9 : f ≠ .retrans_sync)
    (h10 : f ≠ .karn_sync) (h11 : f ≠ .retrans_timer_ge_lastSend)
    (h14 : f ≠ .no_owed_rst) (h15 : f ≠ .not_ended)
    (h16 : f ≠ .not_awaiting_rst) (h17 : f ≠ .not_pending_abort) (h18 : f ≠ .no_abort_call)
    (h20 : f ≠ .rcv_sync) (h21 : f ≠ .recv_buf_bytes)
    (h22 : f ≠ .recv_early_bytes) (h23 : f ≠ .listening_eq) (h24 : f ≠ .agreed_scaling_sync)
    (h24s : f ≠ .agreed_sack_sync)
    (h25 : f ≠ .fin_called_iff) (h26 : f ≠ .fin_sent_iff) (h27 : f ≠ .phase_eq)
    (h28 : f ≠ .live_sync) (h29 : f ≠ .early_above_next) (h30 : f ≠ .state_sync)
    (h31 : f ≠ .rx_ack_window_sync) (h32 : f ≠ .rx_urgent_sync) (h33 : f ≠ .rx_urgent_floor)
    (h34 : f ≠ .sent_before) (h35 : f ≠ .written_eq) (h36 : f ≠ .send_buf_bytes)
    (h37 : f ≠ .listen_sync) (h38 : f ≠ .syn_sent_syns) (h39 : f ≠ .syn_recv_passive)
    (h40 : f ≠ .syn_recv_reopened) (h40l : f ≠ .syn_recv_reopen_log) (h41 : f ≠ .syn_recv_not_resumed)
    (h42 : f ≠ .syn_recv_listen_carried)
    (h44 : f ≠ .syn_unacked_no_text) (h45 : f ≠ .syn_ack_peer_sync) (h46 : f ≠ .tw_una_max)
    (h47 : f ≠ .unsent_syn_no_syns) (h48 : f ≠ .ecn_setup_syn_ack)
    (h49 : f ≠ .syn_probe_unanswered) (h51 : f ≠ .path_room)
    (h52 : f ≠ .our_syns_ws) (h53 : f ≠ .agreed_sync) (h54 : f ≠ .rto_sync)
    (h55 : f ≠ .settings_sync) (h56 : f ≠ .urgent_sync) (h57 : f ≠ .last_send_rto)
    (h58 : f ≠ .kept_fin_backed) (h59 : f ≠ .tw_retransmit_clear) (h60 : f ≠ .settings_reads)
    (h61 : f ≠ .crossing_offers) (h62 : f ≠ .syn_recv_crossing_offer) (hcubic : f ≠ .cubic_sync)
    (h63 : f ≠ .syn_unacked_fin_sent) (h64 : f ≠ .early_fin_below_edge)
    (h65 : f ≠ .syn_unacked_syn_acks) (h66 : f ≠ .syn_ack_ts_stamps) (h67 : f ≠ .syn_sent_edge)
    (h68 : f ≠ .syn_ack_ts_offer) (h69 : f ≠ .unacked_rx_le) (h70 : f ≠ .ack_owed_read) (h71 : f ≠ .stream_closed) (h72 : f ≠ .probe_at_sync)
    (h73 : f ≠ .early_last_newest) (release : f ≠ .orphan_release) (h74 : f ≠ .ka_owed_rxs_due)
    (h75 : f ≠ .passive_binding_sync) (h76 : f ≠ .release_orphaned)
    (h77 : f ≠ .smss_le_send_mss) (h78 : f ≠ .invalid_ack_sync) :
    False := by
  cases f <;> first
    | exact absurd htouched (by decide)
    | contradiction

end TcpLayerTopDataGeneralGoHost
