import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Timers.Tick.TimerMade
import TcpLayer.Lemmas.Timers.Tick.Close.Records
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Recoverable.Tags
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Close.Inc
import TcpLayer.Lemmas.Timers.Tick.Close.Log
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
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopTimersTickCloseRecords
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

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopTimersTickCloseRel

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-! # Phase 4 (`TcpLayerTopTimersTickCloseRel`): a tick that closes a live row keeps `TcpTopRel`

A tick of `Conn::tick` that closes a live row (TIME-WAIT done, the user timeout in
`idle_due`, the R2 abort in `retransmit_timeout`) logs, for the row's record, the
entries `closeEntries t adv fresh expired cause r`: the R1 negative advice (`adv`)
and the R1 report (`fresh`) first, then the expiry (`expired`), the deletion
`.closed t cause` and the close report `r` (the log order:
nothing after the close).

`tick_close_rel`: the row is written back CLOSED and the host's report and advice
flags are raised (`tick_row_for_take_spec`'s result for a row that does not go back
to LISTEN). Given the closed row's slot facts (`hslot1`, from
`TcpLayerTopTimersTickCloseSlot.slotInv_closed`) and the RFC facts of the grown
endpoint log (`hrfc`, from `TcpLayerTopTimersCloseRfc` and the branch's RFC
lemmas), `TcpTopRel` holds of the new host and the log grown by the tick's events,
all at the host clock and all the host's own.
-/

theorem pendingReportsFrom_closeEntries (nm : Nat) (p : Lookup.Pair AddressesRoutes.Address)
    (t : Nat) (adv fresh expired : Bool) (cause : CloseCause) (r : Report)
    (prs : List (Nat × Report)) :
    pendingReportsFrom prs ((closeEntries t adv fresh expired cause r).map (closeEv nm p)) =
      some (upsertReport (if fresh then upsertReport prs nm .excessiveRetransmission else prs)
        nm r) := by
  unfold closeEntries
  cases adv <;> cases fresh <;> cases expired <;> rfl

/-- The close reports a closing tick queues: each one is alone in its slot. -/
def CloseReportOf (crRow : conn.CloseReport) (r : Report) : Prop :=
  (crRow = .Normal ∧ r = .closedNormally) ∨ (crRow = .Aborted ∧ r = .aborted) ∨
    (crRow = .UserTimeout ∧ r = .userTimeout)

theorem rowPendingReports_closed {Bf Rn : Type} {row row1 : conn.Conn Bf Rn}
    {crRow : conn.CloseReport} {r : Report} {fresh : Bool}
    (hcr : CloseReportOf crRow r)
    (hnone : row.reports.close = .None)
    (hclose : row1.reports.close = crRow)
    (hurg : row1.reports.urgent = row.reports.urgent)
    (hurgr : row1.reports.urgent_remaining = row.reports.urgent_remaining)
    (hicmp : row1.reports.icmp = row.reports.icmp)
    (habandoned : row1.reports.abandoned = row.reports.abandoned)
    (hr1 : row1.reports.r1 = (row.reports.r1 || fresh)) :
    ∀ r', r' ∈ rowPendingReports row1 ↔
      r' = r ∨ r' ∈ rowPendingReports row ∨ (fresh = true ∧ r' = .excessiveRetransmission) := by
  intro r'
  unfold rowPendingReports
  rw [hclose, hurg, hurgr, hicmp, habandoned, hr1, hnone]
  rcases hcr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    cases row.reports.r1 <;> cases fresh <;> simp <;> tauto

theorem closeReport_slot {crRow : conn.CloseReport} {r : Report} (hcr : CloseReportOf crRow r) :
    ∀ r', sameReportSlot r' r = false := by
  intro r'
  rcases hcr with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases r' <;> rfl

theorem closeReport_not_live {Bf Rn : Type} {row : conn.Conn Bf Rn} {crRow : conn.CloseReport}
    {r : Report} (hcr : CloseReportOf crRow r) (hnone : row.reports.close = .None) :
    r ∉ rowPendingReports row := by
  rcases hcr with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    cases hu : row.reports.urgent <;> cases hi : row.reports.icmp.active <;>
    cases hr : row.reports.r1 <;> simp [rowPendingReports, hnone, hu, hi, hr]

theorem closeReport_ne_r1 {crRow : conn.CloseReport} {r : Report} (hcr : CloseReportOf crRow r) :
    r ≠ .excessiveRetransmission := by
  rcases hcr with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> intro h <;> cases h

section

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Closing a selected row extends its record and carries the other slots forward. -/
theorem tick_close_rel_of_entries {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {at_ : Usize} {row row1 : conn.Conn Bf Rn} {now : U64}
    {back : Option (conn.Conn Bf Rn) → Rw}
    {events : List (Entry Msg)} {cause : CloseCause}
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
    (hE : ∀ e ∈ events, CloseEntry now.val e)
    (hproj : proj events = [.closed now.val cause])
    (lastEvent : TcpLayerTopInv.LastEvent events)
    (hprs : ∀ prs, pendingReports l = some prs → prs.Nodup →
      (∀ r, (slotRecordId at_ row, r) ∈ prs ↔ r ∈ rowPendingReports row) →
      ∃ prs', pendingReports (l ++ events.map
        (closeEv (slotRecordId at_ row) (endsToPair row.ends))) = some prs' ∧
        prs'.Nodup ∧ ∀ n r, (n, r) ∈ prs' ↔
          (((n, r) ∈ prs ∧ n ≠ slotRecordId at_ row) ∨
            (n = slotRecordId at_ row ∧ r ∈ rowPendingReports row1)))
    (hpend' : row1.reports.pending = true ↔ rowPendingReports row1 ≠ [])
    (hcause : cause ≠ .toListenTimeout)
    (notHard : ∀ passive, cause ≠ .hardIcmp passive)
    (notHandOff : cause ≠ .handOff)
    (kept : ClosedKeeps row row1 cause)
    (hslot1 : ∀ cs0, SlotInv laws config key cookieKey deviceMtu cs0 l s.clock s.reports_owed s.advice_owed at_ row →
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
        inc.agreed (entries inc.log ++ events)
        inc.start.isReopened
        (hostStaleOffer (toHostLog l) cs (slotRecordId at_ row) inc)
        (hostHandedOff (toHostLog l) cs (slotRecordId at_ row) inc) (inc.own.any Ev.isRebuilt) ∧
      NoPendingEndpointObligations tcpEndpointConfig inc.agreed
        (entries inc.log ++ events)
        inc.start.isReopened (cookie := inc.own.any Ev.isRebuilt) ∧
      RetransmittedOnExpiry inc.agreed
        (entries inc.log ++ events) ∧
      ActiveOpenSentOk net inc.agreed
        (entries inc.log ++ events)) :
    TcpTopRel mem laws config key cookieKey deviceMtu (raiseFlags row1 { s with rows := back (some row1) })
      (l ++ events.map
        (closeEv (slotRecordId at_ row) (endsToPair row.ends))) h ∧
    (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At now.val
      (events.map
        (closeEv (slotRecordId at_ row) (endsToPair row.ends))) ∧
    (∀ e ∈ events.map
        (closeEv (slotRecordId at_ row) (endsToPair row.ends)),
      TimerMade (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) e) ∧
    ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (toHostLog (l ++ events.map
        (closeEv (slotRecordId at_ row) (endsToPair row.ends)))) cs' (tcpCookieTags cookieKey) ∧
      RowsInv mem laws config key cookieKey deviceMtu (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ events.map
        (closeEv (slotRecordId at_ row) (endsToPair row.ends))) ∧
      NotBeforeInv deviceMtu mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ events.map
        (closeEv (slotRecordId at_ row) (endsToPair row.ends))) ∧
      DueInv deviceMtu mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ events.map
        (closeEv (slotRecordId at_ row) (endsToPair row.ends))) ∧
      ClosedRecords laws (raiseFlags row1 { s with rows := back (some row1) }) at_ row cs cs' ∧
      OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l
        (events.map
          (closeEv (slotRecordId at_ row) (endsToPair row.ends))) now.val now.val := by
  have hup := slotUpdate_raise (laws := laws) (row1 := row1) hmut
  obtain ⟨hhost, hxopen, hxtime, hsilent, htime, howed⟩ :=
    closeEvs_frame (nm := slotRecordId at_ row) (p := endsToPair row.ends) hE
  have hlive : row.state ≠ .Closed := fun h0 => by rw [h0] at hft; exact hft
  have hci := hRel.clock_inv
  have hlat : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l = now.val := by
    rw [← hci.clock_eq, hnow]
  have hhost_t : ∀ e ∈ toHostLog l, ∀ ta, e.time = some ta → ta ≤ now.val := by
    rw [← hnow]; exact hci.host_time_le
  refine (fun framed => by
    obtain ⟨hRel', cs', hR', hRows', hnb', hdue', hne, hfit⟩ := framed
    exact ⟨hRel', TcpLayerTopTimersTickShared.at_of_time_list _ htime,
      (timerMade_of_closeEvs fun e he => ⟨(hsilent e he).1, (hsilent e he).2.1⟩),
      cs', hR', hRows', hnb', hdue',
      ⟨hne, fun r present => by
        rcases (slot_cases hup hslot at_ r).1 present with ⟨_, same⟩ | ⟨moved, _⟩
        · rw [same]; exact hfit.2
        · exact (moved rfl).elim⟩, hfit.1 hRel'.clock_inv hRel'.host_queue hRows'⟩)
    (rel_of_slot_update_log (timer := ⟨closeEvs_timerFirst hproj lastEvent, fun _ => hft, closeEvs_onlySynOff hE⟩)
      (quiet := fun e he => CallsEv.sizeQuiet_of_below_nil (hsilent e he).1)
      (receiveQuiet := fun e he => CallsEv.receiveQuiet_of_above_nil (hsilent e he).2.1)
      (stillReopen := fun live => (live hst).elim)
      (ordinary := closeEvs_no_handoff (no_handoff_of_close_projection hproj notHandOff))
      (way := closeEvs_oneWay (by rw [hproj]; exact Or.inl rfl))
      (hdtw := fun _ _ hne _ => absurd hst hne) (recordsFit := fun cs' =>
      (ClockInv mem laws config key cookieKey deviceMtu (raiseFlags row1 { s with rows := back (some row1) })
        (l ++ events.map
          (closeEv (slotRecordId at_ row) (endsToPair row.ends))) →
      HostQueueInv mem laws (raiseFlags row1 { s with rows := back (some row1) })
        (l ++ events.map
          (closeEv (slotRecordId at_ row) (endsToPair row.ends))) →
      RowsInv mem laws config key cookieKey deviceMtu (raiseFlags row1 { s with rows := back (some row1) }) cs'
        (l ++ events.map
          (closeEv (slotRecordId at_ row) (endsToPair row.ends))) →
      OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l
        (events.map
          (closeEv (slotRecordId at_ row) (endsToPair row.ends))) now.val now.val) ∧
      RowEnd (bufLaw laws) row1 (cs' (slotRecordId at_ row1)))
    hRel hslot hup raiseFlags_ro raiseFlags_ao hgen hends hbound
    (Or.inl hreset) hlive (Or.inr hst) (fun h0 => absurd hst h0) hhost
    (closeEvs_only_logged_of_close hE) hxopen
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
    hproj hcause notHard hnet htr' hno' hret' hact' hRows.handOffs_complete notHandOff
  refine ⟨_, extendMany inc (events.map Ev.entry), hR', fun n hn => by simp [csAppend, hn], ⟨pre, inc, hcs, by simp [csAppend], rfl, rfl, rfl, rfl⟩, hcar', hls', hws',
    by rw [hup.clock]; exact hslot1 cs hold _ _, fun _ timed => ⟨hok'.1, hok'.2.1, timed hok'.1⟩, fun h0 => absurd hst h0, ?_,
    rowEnd_of_closeEntries hR hRows hslot hft hcs hrmi hE hproj lastEvent hcause notHard kept hgen⟩
  · intro hclk' hq' hrows'
    have hact0 : ActiveRowInc deviceMtu mem laws s cs l at_ row inc := ⟨hslot, hlive, hlast, hrmi⟩
    have hnames : ∀ n, n ∈ names (toHostLog (l ++ events.map
        (closeEv (slotRecordId at_ row) (endsToPair row.ends)))) → n ∈ names (toHostLog l) := by
      intro n hn
      rw [toHostLog_append, hhost, TcpLayerTopRecoverable.names_append, List.mem_append] at hn
      rcases hn with hn | hn
      · exact hn
      · have hn_eq := names_conns hn
        rw [hn_eq]; exact hnm
    have hback : ∀ j r' c, ActiveRowInc deviceMtu mem laws
        (raiseFlags row1 { s with rows := back (some row1) })
        (csAppend cs (slotRecordId at_ row) pre inc (events.map Ev.entry))
        (l ++ events.map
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
      (inc' := extendMany inc (events.map Ev.entry))
      (pre := pre) hci hR hRows hclk' hq' hR' hrows'
      (by rw [hnow]) (by rw [hup.clock, hnow]) hact0 hcs
      (by simp only [csAppend, ↓reduceIte]) (fun n hn => by simp only [csAppend, ite_eq_right hn])
      hnames rfl (fun j r' c ha => Or.inr (hback j r' c ha)) rfl hE
      hproj
      (by rw [TcpLayerTopTimersTickReads.proto_extendMany,
        TcpLayerTopTimersTickCloseInc.entries_map_entry])).2

/-- **A tick that closes a live row keeps `TcpTopRel` (scoped to the given `cs`).** -/
theorem tick_close_rel_of_cs {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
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
    (kept : ClosedKeeps row row1 cause)
    (hslot1 : ∀ cs0, SlotInv laws config key cookieKey deviceMtu cs0 l s.clock s.reports_owed s.advice_owed at_ row →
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
      TimerMade (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) e) ∧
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
      ClosedRecords laws (raiseFlags row1 { s with rows := back (some row1) }) at_ row cs cs' ∧
      OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l
        ((closeEntries now.val adv fresh expired cause r).map
          (closeEv (slotRecordId at_ row) (endsToPair row.ends))) now.val now.val := by
  have hlive : row.state ≠ .Closed := fun state => by rw [state] at hft; exact hft
  have hci := hRel.clock_inv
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
  exact tick_close_rel_of_entries hRel hR hRows oldNotBefore oldDue hnow hslot hmut hft
    hgen hends hbound hreset hst (closeEntries_close now.val adv fresh expired cause r)
    (proj_closeEntries now.val adv fresh expired cause r)
    (TcpLayerTopTimersTickCloseRecords.closeEntries_last now.val adv fresh expired cause r)
    hprs hpend' hcause notHard notHandOff kept hslot1 hrfc

#print axioms tick_close_rel_of_entries
#print axioms tick_close_rel_of_cs
end
end TcpLayerTopTimersTickCloseRel
