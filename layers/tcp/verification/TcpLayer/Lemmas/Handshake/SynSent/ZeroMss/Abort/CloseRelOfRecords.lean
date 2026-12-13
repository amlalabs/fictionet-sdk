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
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.SynRecv.Arm.Rst.Item
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Rfc.ValidTraceUntimedSnocReplyRst
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Recoverable.Tags
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Close.Inc
import TcpLayer.Lemmas.Timers.Tick.Close.Log
import TcpLayer.Lemmas.Timers.Tick.Close.Rel.TickCloseRelWithTiming
import TcpLayer.Lemmas.Timers.Tick.Close.Row
import TcpLayer.Lemmas.Timers.Tick.Close.Slot
import TcpLayer.Lemmas.Timers.Tick.Frame
import TcpLayer.Lemmas.Timers.Tick.Frame.Log
import TcpLayer.Lemmas.Timers.Tick.Host.TickLoopDone
import TcpLayer.Lemmas.Timers.Tick.LogParts
import TcpLayer.Lemmas.Timers.Tick.Now
import TcpLayer.Lemmas.Timers.Tick.Reads
import TcpLayer.Lemmas.Timers.Tick.Reads.Entries
import TcpLayer.Lemmas.Timers.Tick.Reads.Lists
import TcpLayer.Lemmas.Timers.Tick.Shared.EvTimeLeOfRecReads
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Arrive.EchoesUnsent
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickSlot
open TcpLayerTopTimersTickNow
open TcpLayerTopTimersTickFrame
open TcpLayerTopTimersTickFrameLog
open TcpLayerTickRowForTake
open TcpLayerTopTimersTickHost
open TcpLayerTopTimersTickLogParts
open TcpLayerTopTimersTickReads (extendMany csAppend tickTag)
open TcpLayerTopTimersTickCloseLog
open TcpLayerTopTimersTickCloseInc
open TcpLayerTopTimersTickCloseRel
open TcpLayerTopAssembly
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
open TcpLayerTopHandshakeSynRecvRstRfc (rstTx)
open TcpLayerTopHandshakeSynRecvArmRstItem (rstStamp rstMore)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopHandshakeSynSentZeroMssAbort

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-! # SYN-SENT `<SYN,ACK>` that leaves no send room: reset, then abort (RFC 9293 §3.10.7.3)

RFC 9293 §3.10.7.3, SYN-SENT, fourth check, with the named rule of
`TcpProtoSpec.noSendRoom` (§3.7.1): a `<SYN,ACK>` with an acceptable ACK and no
RST whose effective send MSS would be zero is answered with
`<SEQ=SEG.ACK><CTL=RST>` and the connection is aborted in response to it
(`TcpProtoSpec.synSentNoRoomAbort`, a cause in `AbortCloseOk`). The Rust
(`arrive.Conn.arrive_syn_sent`) resets the row (`arrive.Conn.reset`, the
`.aborted` close report) and `take_general` queues the reset.

* `close_rel_of_records`: the closing-tick relation of
  `TcpLayerTopTimersTickCloseRel` with its RFC facts asked of the call's own
  record logs.
* `arrive_synSent_zeroMss_synAck`: the arrival as an `ArriveObl` step. Its log
  is the reset step (`connRstOwe`, through
  `TcpLayerTopHandshakeConnRstStep.connRst_step_rel_rstTx`) followed by the
  record's `.wire (.closed t .abort)` and `.report t .aborted`.
-/

/-- `TcpLayerTopTimersTickCloseRel.tick_close_rel_of_cs` with the RFC facts
of the grown log asked only of the record logs `cs` the call names (`hrfc`), so a
caller that knows that record's last log (here: the log the reset step left)
can give them. -/
theorem close_rel_of_records {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {at_ : Usize} {row row1 : conn.Conn Bf Rn} {now : U64}
    {back : Option (conn.Conn Bf Rn) → Rw}
    {adv fresh expired : Bool} {cause : CloseCause} {r : Report} {crRow : conn.CloseReport}
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    {cs : Nat → List (Inc Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (oldNotBefore : NotBeforeInv deviceMtu mem laws s cs l)
    (oldDue : DueInv deviceMtu mem laws s cs l)
    (hnow : s.clock = now)
    (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back))
    (hft : HasFourTuple row.state)
    (hgen : row1.generation = row.generation)
    (hends : row1.ends = row.ends)
    (hbound : row1.bound = row.bound)
    (hreset : row1.reset = row.reset)
    (hst : row1.state = .Closed)
    (hcr : CloseReportOf crRow r)
    (hclose : row1.reports.close = crRow)
    (hpend : row1.reports.pending = true)
    (hurg : row1.reports.urgent = row.reports.urgent)
    (hurgr : row1.reports.urgent_remaining = row.reports.urgent_remaining)
    (hicmp : row1.reports.icmp = row.reports.icmp)
    (habandoned : row1.reports.abandoned = row.reports.abandoned)
    (hr1 : row1.reports.r1 = (row.reports.r1 || fresh))
    (hcause : cause ≠ .toListenTimeout)
    (notHard : ∀ passive, cause ≠ .hardIcmp passive)
    (notHandOff : cause ≠ .handOff)
    (hslot1 : ∀ cs, SlotInv laws config key cookieKey deviceMtu cs l s.clock s.reports_owed s.advice_owed at_ row →
      ∀ (cs' : Nat → List (Inc Msg)) (l' : List (CallsEv Msg)),
        SlotInv laws config key cookieKey deviceMtu cs' l' s.clock (row1.reports.pending || s.reports_owed)
          (row1.retrans.negative_advice_owed || s.advice_owed) at_ row1)
    (hrfc : ∀ (inc : Inc Msg) (net : Network),
      SlotInv laws config key cookieKey deviceMtu cs l s.clock s.reports_owed s.advice_owed at_ row →
      (cs (slotRecordId at_ row)).getLast? = some inc →
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc →
      network inc.pair = some net →
      EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes deviceMtu) key net 0 tcpEndpointConfig
        inc.agreed (entries inc.log) inc.start.isReopened
        (hostStaleOffer (toHostLog l) cs (slotRecordId at_ row) inc)
        (hostHandedOff (toHostLog l) cs (slotRecordId at_ row) inc) (inc.own.any Ev.isRebuilt) →
      (∀ x ∈ entries inc.log, x.time ≤ now.val) →
      EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes deviceMtu) key net 0 tcpEndpointConfig
        inc.agreed (entries inc.log ++ closeEntries now.val adv fresh expired cause r)
        inc.start.isReopened
        (hostStaleOffer (toHostLog l) cs (slotRecordId at_ row) inc)
        (hostHandedOff (toHostLog l) cs (slotRecordId at_ row) inc) (inc.own.any Ev.isRebuilt) ∧
      NoPendingEndpointObligations tcpEndpointConfig inc.agreed
        (entries inc.log ++ closeEntries now.val adv fresh expired cause r)
        inc.start.isReopened (cookie := inc.own.any Ev.isRebuilt) ∧
      RetransmittedOnExpiry inc.agreed
        (entries inc.log ++ closeEntries now.val adv fresh expired cause r) ∧
      ActiveOpenSentOk net inc.agreed
        (entries inc.log ++ closeEntries now.val adv fresh expired cause r)) :
    TcpTopRel mem laws config key cookieKey deviceMtu (raiseFlags row1 { s with rows := back (some row1) })
      (l ++ (closeEntries now.val adv fresh expired cause r).map
        (closeEv (slotRecordId at_ row) (endsToPair row.ends))) h ∧
    (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At now.val
      ((closeEntries now.val adv fresh expired cause r).map
        (closeEv (slotRecordId at_ row) (endsToPair row.ends))) ∧
    (∀ e ∈ (closeEntries now.val adv fresh expired cause r).map
        (closeEv (slotRecordId at_ row) (endsToPair row.ends)),
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Own e) ∧
    ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (toHostLog (l ++ (closeEntries now.val adv fresh expired cause r).map
        (closeEv (slotRecordId at_ row) (endsToPair row.ends)))) cs' (tcpCookieTags cookieKey) ∧
      RowsInv mem laws config key cookieKey deviceMtu (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ (closeEntries now.val adv fresh expired cause r).map
        (closeEv (slotRecordId at_ row) (endsToPair row.ends))) ∧
      NotBeforeInv deviceMtu mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ (closeEntries now.val adv fresh expired cause r).map
        (closeEv (slotRecordId at_ row) (endsToPair row.ends))) ∧
      DueInv deviceMtu mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ (closeEntries now.val adv fresh expired cause r).map
        (closeEv (slotRecordId at_ row) (endsToPair row.ends))) ∧
      (∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) ∧
      OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l
        ((closeEntries now.val adv fresh expired cause r).map
          (closeEv (slotRecordId at_ row) (endsToPair row.ends))) now.val now.val := by
  have hup := slotUpdate_raise (laws := laws) (row1 := row1) hmut
  have hE := closeEntries_close now.val adv fresh expired cause r
  obtain ⟨hhost, hxopen, hxtime, hsilent, htime, howed⟩ :=
    closeEvs_frame (nm := slotRecordId at_ row) (p := endsToPair row.ends) hE
  have hlive : row.state ≠ .Closed := fun h0 => by rw [h0] at hft; exact hft
  have hci := hRel.clock_inv
  have hlat : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l = now.val := by
    rw [← hci.clock_eq, hnow]
  have hhost_t : ∀ e ∈ toHostLog l, ∀ ta, e.time = some ta → ta ≤ now.val := by
    rw [← hnow]; exact hci.host_time_le
  -- the row was live, so it had no close report
  have hnone : row.reports.close = .None :=
    (slotInv_of_invs hci hRel.host_queue hRows oldNotBefore oldDue hslot).live_no_close_report hlive
  have hrpr := rowPendingReports_closed (fresh := fresh) hcr hnone hclose hurg hurgr hicmp habandoned hr1
  have hprs := closeEvs_prs (row0 := row) (row1 := row1) (l := l)
    (pendingReportsFrom_closeEntries (slotRecordId at_ row) (endsToPair row.ends) now.val adv
      fresh expired cause r)
    (closeReport_slot hcr) (closeReport_not_live hcr hnone) (closeReport_ne_r1 hcr) hrpr
  have hpend' : row1.reports.pending = true ↔ rowPendingReports row1 ≠ [] :=
    ⟨fun _ => List.ne_nil_of_mem ((hrpr r).2 (Or.inl rfl)), fun _ => hpend⟩
  refine (fun framed => by
    obtain ⟨hRel', cs', hR', hRows', hnb', hdue', hne, hfit⟩ := framed
    exact ⟨hRel', TcpLayerTopTimersTickShared.at_of_time_list _ htime,
      (fun e he => ⟨(hsilent e he).1, (hsilent e he).2.1⟩),
      cs', hR', hRows', hnb', hdue', hne, hfit hRel'.clock_inv hRel'.host_queue hRows'⟩)
    (rel_of_slot_update_log
      (quiet := fun e he => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp he; exact TcpLayerTopTimersTickCloseLog.closeEv_sizeQuiet _ _ _)
      (stillReopen := fun live => (live hst).elim)
      (ordinary := closeEvs_no_handoff (no_handoff_of_close_projection (proj_closeEntries now.val adv fresh expired cause r) notHandOff))
      (hdtw := fun _ _ hne _ => absurd hst hne) (recordsFit := fun cs' =>
      ClockInv mem laws config.receive_bytes key cookieKey deviceMtu (raiseFlags row1 { s with rows := back (some row1) })
        (l ++ (closeEntries now.val adv fresh expired cause r).map
          (closeEv (slotRecordId at_ row) (endsToPair row.ends))) →
      HostQueueInv mem laws (raiseFlags row1 { s with rows := back (some row1) })
        (l ++ (closeEntries now.val adv fresh expired cause r).map
          (closeEv (slotRecordId at_ row) (endsToPair row.ends))) →
      RowsInv mem laws config key cookieKey deviceMtu (raiseFlags row1 { s with rows := back (some row1) }) cs'
        (l ++ (closeEntries now.val adv fresh expired cause r).map
          (closeEv (slotRecordId at_ row) (endsToPair row.ends))) →
      OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l
        ((closeEntries now.val adv fresh expired cause r).map
          (closeEv (slotRecordId at_ row) (endsToPair row.ends))) now.val now.val)
    hRel hslot hup raiseFlags_ro raiseFlags_ao hgen hends hbound
    (Or.inl hreset) hlive (Or.inr hst) (fun h0 => absurd hst h0) hhost
    (closeEvs_no_wire_close_of_close (closeEntries_close now.val adv fresh expired cause r)) (closeEvs_no_rtt_cleared_of_close (closeEntries_close now.val adv fresh expired cause r)) hxopen
    (by rw [hnow]; exact hxtime) (TcpLayerTopTimersTickFrameLog.SlotLogObservation.silent hRel.kept hsilent) (by rw [hnow]; exact htime) (fun _ => howed) hprs hpend' hR hRows oldNotBefore oldDue ?_)
  intro hold
  have hft4 := hold.slot_wf.connected
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, inc, hlast, hrmi, _⟩ := hft4 hft
  obtain ⟨pre, hcs⟩ := List.getLast?_eq_some_iff.1 hlast
  have hnm := hrmi.in_names
  have hmem : inc ∈ cs (slotRecordId at_ row) := by
    rw [hcs]; exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨net, hnet, _, htr0⟩ := (hR.1 _ hnm).2.2.2.2.2.2.2.2 inc hmem
  have htimes := TcpLayerTopRecoverable.entries_time_le_of_hostReads hR hhost_t hnm inc hmem
  obtain ⟨htr', hno', hret', hact'⟩ := hrfc inc net hold hlast hrmi hnet htr0 htimes
  obtain ⟨hR', hok', hcar', hls', hws'⟩ := close_record (config := config) hR hnm hcs
    (hrmi.pair_eq hft) (hRows.reopen_no_syn_data _ hnm) (hRows.listen_start_clean _ hnm)
    (hRows.all_syns_ws _ hnm inc hmem) hrmi.not_ended hlat hhost_t hE
    (proj_closeEntries now.val adv fresh expired cause r) hcause notHard hnet htr' hno' hret' hact' hRows.handOffs_complete notHandOff
  refine ⟨_, extendMany inc ((closeEntries now.val adv fresh expired cause r).map Ev.entry), hR', fun n hn => by simp [csAppend, hn], ⟨pre, inc, hcs, by simp [csAppend], rfl, rfl, rfl, rfl⟩, hcar', hls', hws',
    by rw [hup.clock]; exact hslot1 cs hold _ _, fun _ timed => ⟨hok'.1, hok'.2.1, timed hok'.1⟩, fun h0 => absurd hst h0, ?_⟩
  · intro hclk' hq' hrows'
    have hact0 : ActiveRowInc deviceMtu mem laws s cs l at_ row inc := ⟨hslot, hlive, hlast, hrmi⟩
    have hnames : ∀ n, n ∈ names (toHostLog (l ++ (closeEntries now.val adv fresh expired cause r).map
        (closeEv (slotRecordId at_ row) (endsToPair row.ends)))) → n ∈ names (toHostLog l) := by
      intro n hn
      rw [toHostLog_append, hhost, TcpLayerTopRecoverable.names_append, List.mem_append] at hn
      rcases hn with hn | hn
      · exact hn
      · have hn_eq := names_conns hn
        rw [hn_eq]; exact hnm
    have hback : ∀ j r' c, ActiveRowInc deviceMtu mem laws
        (raiseFlags row1 { s with rows := back (some row1) })
        (csAppend cs (slotRecordId at_ row) pre inc ((closeEntries now.val adv fresh expired cause r).map Ev.entry))
        (l ++ (closeEntries now.val adv fresh expired cause r).map
          (closeEv (slotRecordId at_ row) (endsToPair row.ends))) j r' c →
        j ≠ at_ ∧ slotRecordId j r' ≠ slotRecordId at_ row ∧ ActiveRowInc deviceMtu mem laws s cs l j r' c := by
      intro j r' c ha
      rcases (slot_cases hup hslot j r').1 ha.1 with ⟨rfl, rfl⟩ | ⟨hj, hs⟩
      · exact False.elim (ha.2.1 hst)
      · have hid : slotRecordId j r' ≠ slotRecordId at_ row := fun heq => hj (slotRecordId_eq_iff heq)
        have hlast' : (cs (slotRecordId j r')).getLast? = some c := by
          simpa only [csAppend, ite_eq_right hid] using ha.2.2.1
        exact ⟨hj, hid, hs, ha.2.1, hlast',
          rmi_last_of_slot (slotInv_of_invs hci hRel.host_queue hRows oldNotBefore oldDue hs) ha.2.1 hlast'⟩
    exact (onTime_of_closeEvs
      (inc' := extendMany inc ((closeEntries now.val adv fresh expired cause r).map Ev.entry))
      (pre := pre) hci hR hRows hclk' hq' hR' hrows'
      (by rw [hnow]) (by rw [hup.clock, hnow]) hact0 hcs
      (by simp only [csAppend, ↓reduceIte]) (fun n hn => by simp only [csAppend, ite_eq_right hn])
      hnames rfl (fun j r' c ha => Or.inr (hback j r' c ha)) rfl hE
      (proj_closeEntries now.val adv fresh expired cause r)
      (by rw [TcpLayerTopTimersTickReads.proto_extendMany,
        TcpLayerTopTimersTickCloseInc.entries_map_entry])).2

/-- The row `arrive.Conn.reset` leaves (`reset_sync_spec`), with its cold mask `cm`. -/
abbrev resetRow {B E : Type} (c : conn.Conn B E) (cm : U8) : conn.Conn B E :=
  { c with
    incarnation.state := conn.State.Closed,
    owes := TcpLayerTopCloseSpec.resetOwes c.reset,
    incarnation.ack_owed := false,
    changed := true,
    incarnation.cold_mask := cm,
    incarnation.timers := conn.Timers.NONE,
    incarnation.send.fin := conn.Fin.None,
    incarnation.retrans.first_handoff := .None,
    incarnation.tw_at_far := false,
    send_buffer := { c.send_buffer with start := 0#usize, len := 0#usize },
    recv_buffer := { c.recv_buffer with start := 0#usize, len := 0#usize },
    early := { c.early with len := 0#usize, dropped := 0#u64 },
    sacked := { c.sacked with len := 0#usize, dropped := 0#u64 },
    flight := TcpEffect.flightCleared c.flight,
    incarnation.keep_alive_at := seq.FAR,
    incarnation.user_timeout_at := seq.FAR,
    incarnation.keep_alive_owed := conn.KeepAlive.No,
    reopen := TcpLayerTopCloseSpec.reopenStateNoneVal,
    reports := { c.reports with close := conn.CloseReport.Aborted, pending := true } }

/-- The row `arrive.Conn.reset` leaves is a well-formed closed slot. -/
theorem reset_slot_inv {cs cs' : Nat → List (Inc Msg)} {l l' : List (CallsEv Msg)} {slot : Usize}
    {clk : U64} {ro ao ro' ao' : Bool} {row : conn.Conn Bf Rn} {cm : U8}
    (old : SlotInv laws config key cookieKey deviceMtu cs l clk ro ao slot row)
    (tuple : HasFourTuple row.state) (reset : row.reset = .None)
    (hro : ro' = false → (resetRow row cm).reports.pending = false)
    (hao : ao' = false → (resetRow row cm).retrans.negative_advice_owed = false)
    (sound : ColdMaskSound (resetRow row cm))
    (deferred : (cm.val &&& conn.COLD_DEFERRED.val) = 0) :
    SlotInv laws config key cookieKey deviceMtu cs' l' clk ro' ao' slot (resetRow row cm) := by
  have recv := old.slot_wf.recv_ring
  have send := old.slot_wf.send_ring
  exact TcpLayerTopTimersTickCloseSlot.slotInv_closed old tuple rfl old.row_now_le
    hro hao sound rfl rfl rfl rfl
    (TcpLayerTopTimersTickCloseRow.ringWf_cleared recv)
    (TcpLayerTopTimersTickCloseRow.ringWf_cleared send)
    (TcpLayerTopTimersTickCloseRow.runsInv_cleared _ _ _ _)
    (TcpLayerTopTimersTickCloseRow.runsInv_cleared _ _ _ _)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by change TcpLayerTopCloseSpec.resetOwes row.reset = (match row.reset with
      | .None => false | .Owed .. => true); rw [reset]; rfl)
    rfl deferred rfl rfl rfl rfl

end

/-! ## Facts the zero-MSS `<SYN,ACK>` branch reads -/

/-- RFC 9293 §3.10.7.3 in SYN-SENT for a `<SYN,ACK>` without RST: the segment is
dropped with a reset (an unacceptable ACK, or `noSendRoom`), or processed. -/
theorem action_of_actionOk_synSent_synAck {net : TcpProtoSpec.Network} (cfg : LocalConfig) (a : Agreed) (p : List Event)
    (x : Rx) (hph : phase a p = .synSent) (hack : x.seg.header.flags.ack = true)
    (hrst : x.seg.header.flags.rst = false) (hsyn : x.seg.header.flags.syn = true)
    (h : ActionOk net cfg a p x) : x.d.action = .process ∨ x.d.action = .replyRst := by
  unfold ActionOk at h
  simp only [hph, hack, hrst, hsyn, Bool.and_false, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, true_and] at h
  by_cases hbad : le32 x.seg.header.ack ((sndState a p).iss.getD 0) = true ∨
      lt32 (sndState a p).nxt x.seg.header.ack = true
  · rw [ite_eq_left hbad] at h
    exact Or.inr h
  · rw [ite_eq_right hbad] at h
    by_cases hunsent : cfg.checkSynSentTsEcho = true ∧ synSentUnsentEcho cfg p x = true
    · rw [ite_eq_left hunsent] at h
      exact Or.inr h
    · rw [ite_eq_right hunsent] at h
      rcases h with h | ⟨_, h⟩
      · exact Or.inl h
      · exact Or.inr h

/-- The reset `take_general` queues after the row was reset: the closed row's
marks (`ResetMarks`: TOS 0, no hop limit), `<SEQ=SEG.ACK><CTL=RST>`, matched by
the reset `rstTx` the record's log sends with no DiffServ codepoint. -/
theorem owedItem_rstTx_closed {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {net : Network} (o : Owed) (x : Rx) (m : RecvMore) (t : Nat) (present : Bool) (ecr : U32)
    (held : UInt32 → Bool)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc) (hft : HasFourTuple row.state)
    (hnet : network inc.pair = some net)
    (hackSet : x.seg.header.flags.ack = true)
    (hends : o.ends = row.ends) (htos : o.tos = 0#u8) (hhop : o.hop_limit = none)
    (hpres : o.ts_present = present) (hval : o.ts_val = 0#u32) (hecr : o.ts_ecr = ecr)
    (hseq : x.seg.header.ack = UInt32.ofNat o.seq.val) (hak : o.ack = 0#u32)
    (hfl : o.flags = arrive.RST)
    (hdp : x.seg.header.dstPort = inc.pair.localSocket.port)
    (hsp : x.seg.header.srcPort = inc.pair.remoteSocket.port)
    (hitem_mss : o.syn_mss = 0#u16 := by first | rfl | assumption) :
    OwedItemMatches o (.conn inc.pair.localSocket.address inc.pair.remoteSocket.address
      (rstTx net x.seg t (rstStamp present ecr) held) { rstMore inc x m with diffserv := 0 }) := by
  have hinfo := TcpLayerTopCloseHelpers.network_of_endsToPair (hm.pair_eq hft)
  have hnet_eq : net = (match row.ends.network with
      | .V4 l r => TcpProtoSpec.Network.ipv4 l.bv r.bv
      | .V6 l r => TcpProtoSpec.Network.ipv6 l.bv r.bv) := by
    rw [hinfo.network_eq] at hnet; exact Option.some.inj hnet.symm
  rw [TcpLayerTopHandshakeSynRecvRstRfc.rstTx_of_ack net x.seg t (rstStamp present ecr) held hackSet]
  have hf := TcpLayerTopHandshakeSynRecvRstRfc.replyRstTx_fields net x.seg t (rstStamp present ecr) held
  unfold OwedItemMatches
  rw [hends]
  dsimp only
  refine {
    source := hinfo.local_address, destination := hinfo.remote_address, diffserv := ?_, ttl := ?_, source_port := ?_
    destination_port := ?_, sequence := ?_, acknowledgment := ?_, flags := ?_, window := ?_
    urgent := ?_, payload := ?_, options := ?_, bytes := ?_, dont_fragment := ?_, ect := ?_
    encodes := ?_
  }
  · rw [htos]; rfl
  · intro v hv
    rw [hhop] at hv
    cases hv
  · rw [hf.1, hdp, hinfo.local_port]
  · rw [hf.2.1, hsp, hinfo.remote_port]
  · rw [hf.2.2.1, hseq]
  · rw [hf.2.2.2.1, hak]; rfl
  · rw [hf.2.2.2.2.1, hfl, show arrive.RST = 4#u8 by rewrite [arrive.RST_eq]; rfl]; rfl
  · exact hf.2.2.2.2.2.1
  · exact hf.2.2.2.2.2.2.1
  · exact hf.2.2.2.2.2.2.2.2
  · rw [hf.2.2.2.2.2.2.2.1, hpres, hval, hecr]
    cases present <;> rfl
  · show WireRoundTrip.encode net _ = WireRoundTrip.encode _ (WireRoundTrip.sent net _)
    rw [hnet_eq]
    exact (TcpLayerTopHandshakeSynRecvArmRstItem.encode_sent_eq _ _).symm
  · rfl
  · show false = ((o.tos.val % 4 == 2) || (o.tos.val % 4 == 1))
    rw [htos]; rfl
  · have he := TcpLayerTopHandshakeSynRecvRstRfc.replyRstTx_encodes net x.seg t
      (rstStamp present ecr) held
    rw [hnet_eq] at he ⊢
    exact he

/-! ## A `<SYN,ACK>` with an acceptable ACK that leaves no send room -/

variable {M Bf Rn Rw Ow : Type}

/-- The native zero-MSS `<SYN,ACK>` branch of `arrive.Conn.arrive_syn_sent`: ACK
set and acceptable (`SND.UNA < SEG.ACK =< SND.NXT`), no RST, a SYN, an effective
send MSS of zero, and room in the reset ring. -/
def SynSentZeroSynAckGuard {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) (s : Tcp M Bf Rn Rw Ow) (time : Nat) (row : conn.Conn Bf Rn)
    (decoded : fictionet_proto_tcp.segment.Decoded) : Prop :=
  ((decoded.fields.flags &&& arrive.ACK) != 0#u8) = true ∧
  ((decoded.fields.flags &&& arrive.RST) != 0#u8) = false ∧
  ((decoded.fields.flags &&& arrive.SYN) != 0#u8) = true ∧
  (∀ ack, seq.lift_seq row.send.una decoded.fields.acknowledgment = ok ack →
    (((ack <= row.send.iss) || (ack > row.send.max)) ||
      TcpEffect.echoesUnsentAt row time
        (decoded.options.timestamps.map fun ts => (ts.value, ts.echo))) = false) ∧
  arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst row decoded.options.mss
    (core.option.Option.is_some decoded.options.timestamps) = ok 0#u64 ∧
  s.owed_len.val < ((owedLaw laws).view s.owed).length

#print axioms close_rel_of_records
#print axioms action_of_actionOk_synSent_synAck
#print axioms owedItem_rstTx_closed
#print axioms reset_slot_inv
end TcpLayerTopHandshakeSynSentZeroMssAbort
