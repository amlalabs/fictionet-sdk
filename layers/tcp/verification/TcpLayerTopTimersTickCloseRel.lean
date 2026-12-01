import TcpLayerTopTimersTickCloseInc
import TcpLayerTopTimersTickCloseSlot
import TcpLayerTopTimersTickHost

/-! # Phase 4 (`TcpLayerTopTimersTickCloseRel`): a tick that closes a live row keeps `TcpTopRel`

A tick of `Conn::tick` that closes a live row (TIME-WAIT done, the user timeout in
`idle_due`, the R2 abort in `retransmit_timeout`) logs, for the row's record, the
entries `closeEntries t adv fresh expired cause r`: the R1 negative advice (`adv`)
and the R1 report (`fresh`) first, then the expiry (`expired`), the deletion
`.closed t cause` and the close report `r` (the log order posted by AGY at 22:15:
nothing after the close).

`tick_close_rel`: the row is written back CLOSED and the host's report and advice
flags are raised (`tick_row_for_take_spec`'s result for a row that does not go back
to LISTEN). Given the closed row's slot facts (`hslot1`, from
`TcpLayerTopTimersTickCloseSlot.slotInv_closed`) and the RFC facts of the grown
endpoint log (`hrfc`, from `TcpLayerTopTimersCloseRfc` and the branch's RFC
lemmas), `TcpTopRel` holds of the new host and the log grown by the tick's events,
all at the host clock and all the host's own.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickSlot
open TcpLayerTopTimersTickNow
open TcpLayerTopTimersTickFrame
open TcpLayerTopTimersTickFrameLog
open TcpLayerTopTimersTickTake
open TcpLayerTopTimersTickHost
open TcpLayerTopTimersTickLogParts
open TcpLayerTopTimersTickReads (extendMany csAppend tickTag)
open TcpLayerTopTimersTickCloseLog
open TcpLayerTopTimersTickCloseInc

set_option autoImplicit false

namespace TcpLayerTopTimersTickCloseRel

/-- The entries a closing tick logs at `t`: the R1 negative advice (`adv`), the R1
report (`fresh`), the expiry (`expired`), the deletion and the close report `r`. -/
def closeEntries (t : Nat) (adv fresh expired : Bool) (cause : CloseCause) (r : Report) :
    List (Entry Msg) :=
  (if adv then [.negativeAdvice t] else []) ++
  (if fresh then [.report t .excessiveRetransmission] else []) ++
  (if expired then [.timerExpired t] else []) ++
  [.wire (.closed t cause), .report t r]

theorem closeEntries_close (t : Nat) (adv fresh expired : Bool) (cause : CloseCause)
    (r : Report) : ∀ e ∈ closeEntries t adv fresh expired cause r, CloseEntry t e := by
  intro e he
  unfold closeEntries at he
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ((h | h) | h) | (rfl | rfl)
  · cases adv <;> simp at h; subst h; exact Or.inr (Or.inr (Or.inr rfl))
  · cases fresh <;> simp at h; subst h; exact Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))
  · cases expired <;> simp at h; subst h; exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨_, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))

theorem proj_closeEntries (t : Nat) (adv fresh expired : Bool) (cause : CloseCause)
    (r : Report) : proj (closeEntries t adv fresh expired cause r) = [.closed t cause] := by
  unfold closeEntries
  cases adv <;> cases fresh <;> cases expired <;> rfl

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

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **A tick that closes a live row keeps `TcpTopRel` (scoped to the given `cs`).** -/
theorem tick_close_rel_of_cs {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {at_ : Usize} {row row1 : conn.Conn Bf Rn} {now : U64}
    {back : Option (conn.Conn Bf Rn) → Rw}
    {adv fresh expired : Bool} {cause : CloseCause} {r : Report} {crRow : conn.CloseReport}
    (hRel : TcpTopRel mem laws config key s l h)
    {cs : Nat → List (Inc Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (oldNotBefore : NotBeforeInv mem laws s cs l)
    (oldDue : DueInv mem laws s cs l)
    (hnow : s.clock = now)
    (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back))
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
    (hslot1 : ∀ cs0, SlotInv laws config key cs0 l s.clock s.reports_owed s.advice_owed at_ row →
      ∀ (cs' : Nat → List (Inc Msg)) (l' : List (CallsEv Msg)),
        SlotInv laws config key cs' l' s.clock (row1.reports.pending || s.reports_owed)
          (row1.retrans.negative_advice_owed || s.advice_owed) at_ row1)
    (hrfc : ∀ (inc : Inc Msg) (net : Network),
      SlotInv laws config key cs l s.clock s.reports_owed s.advice_owed at_ row →
      (cs (slotRecordId at_ row)).getLast? = some inc →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc →
      network inc.pair = some net →
      EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 tcpEndpointConfig
        inc.agreed (entries inc.log) inc.start.isReopened →
      (∀ x ∈ entries inc.log, x.time ≤ now.val) →
      EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 tcpEndpointConfig
        inc.agreed (entries inc.log ++ closeEntries now.val adv fresh expired cause r)
        inc.start.isReopened ∧
      NoPendingEndpointObligations tcpEndpointConfig inc.agreed
        (entries inc.log ++ closeEntries now.val adv fresh expired cause r)
        inc.start.isReopened ∧
      RetransmittedOnExpiry inc.agreed
        (entries inc.log ++ closeEntries now.val adv fresh expired cause r) ∧
      ActiveOpenSentOk net inc.agreed
        (entries inc.log ++ closeEntries now.val adv fresh expired cause r)) :
    TcpTopRel mem laws config key (raiseFlags row1 { s with rows := back (some row1) })
      (l ++ (closeEntries now.val adv fresh expired cause r).map
        (closeEv (slotRecordId at_ row) (endsToPair row.ends))) h ∧
    (tcpHostForm config.receive_bytes key).At now.val
      ((closeEntries now.val adv fresh expired cause r).map
        (closeEv (slotRecordId at_ row) (endsToPair row.ends))) ∧
    (∀ e ∈ (closeEntries now.val adv fresh expired cause r).map
        (closeEv (slotRecordId at_ row) (endsToPair row.ends)),
      (tcpHostForm config.receive_bytes key).Own e) ∧
    ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog (l ++ (closeEntries now.val adv fresh expired cause r).map
        (closeEv (slotRecordId at_ row) (endsToPair row.ends)))) cs' ∧
      RowsInv mem laws config key (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ (closeEntries now.val adv fresh expired cause r).map
        (closeEv (slotRecordId at_ row) (endsToPair row.ends))) ∧
      NotBeforeInv mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ (closeEntries now.val adv fresh expired cause r).map
        (closeEv (slotRecordId at_ row) (endsToPair row.ends))) ∧
      DueInv mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ (closeEntries now.val adv fresh expired cause r).map
        (closeEv (slotRecordId at_ row) (endsToPair row.ends))) ∧
      (∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) ∧
      OnTime (tcpHostForm config.receive_bytes key) l
        ((closeEntries now.val adv fresh expired cause r).map
          (closeEv (slotRecordId at_ row) (endsToPair row.ends))) now.val now.val := by
  have hup := slotUpdate_raise (laws := laws) (row1 := row1) hmut
  have hE := closeEntries_close now.val adv fresh expired cause r
  obtain ⟨hhost, hxopen, hxtime, hsilent, htime, howed⟩ :=
    closeEvs_frame (nm := slotRecordId at_ row) (p := endsToPair row.ends) hE
  have hlive : row.state ≠ .Closed := fun h0 => by rw [h0] at hft; exact hft
  have hci := hRel.clock_inv
  have hlat : (tcpHostForm config.receive_bytes key).latest l = now.val := by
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
    (rel_of_slot_update_log (hdtw := fun _ _ hne _ => absurd hst hne) (recordsFit := fun cs' =>
      ClockInv mem laws config.receive_bytes key (raiseFlags row1 { s with rows := back (some row1) })
        (l ++ (closeEntries now.val adv fresh expired cause r).map
          (closeEv (slotRecordId at_ row) (endsToPair row.ends))) →
      HostQueueInv mem laws (raiseFlags row1 { s with rows := back (some row1) })
        (l ++ (closeEntries now.val adv fresh expired cause r).map
          (closeEv (slotRecordId at_ row) (endsToPair row.ends))) →
      RowsInv mem laws config key (raiseFlags row1 { s with rows := back (some row1) }) cs'
        (l ++ (closeEntries now.val adv fresh expired cause r).map
          (closeEv (slotRecordId at_ row) (endsToPair row.ends))) →
      OnTime (tcpHostForm config.receive_bytes key) l
        ((closeEntries now.val adv fresh expired cause r).map
          (closeEv (slotRecordId at_ row) (endsToPair row.ends))) now.val now.val)
    hRel hslot hup raiseFlags_ro raiseFlags_ao hgen hends hbound
    hreset hlive (Or.inr hst) (fun h0 => absurd hst h0) hhost
    (closeEvs_no_wire_close_of_close (closeEntries_close now.val adv fresh expired cause r)) (closeEvs_no_rtt_cleared_of_close (closeEntries_close now.val adv fresh expired cause r)) hxopen
    (by rw [hnow]; exact hxtime) hsilent (by rw [hnow]; exact htime) howed hprs hpend' hR hRows oldNotBefore oldDue ?_)
  intro hold
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hft4⟩ := hold.slot_wf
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
    (proj_closeEntries now.val adv fresh expired cause r) hcause notHard hnet htr' hno' hret' hact'
  refine ⟨_, _, hR', fun n hn => by simp [csAppend, hn], fun c hc => ?_, hcar', hls', hws',
    by rw [hup.clock]; exact hslot1 cs hold _ _, fun _ => hok', fun h0 => absurd hst h0, ?_⟩
  · simp only [csAppend, ↓reduceIte, List.mem_append, List.mem_singleton] at hc
    rcases hc with hc | rfl
    · left; rw [hcs, List.dropLast_concat]; exact hc
    · right; rfl
  · intro hclk' hq' hrows'
    have hact0 : ActiveRowInc mem laws s cs l at_ row inc := ⟨hslot, hlive, hlast, hrmi⟩
    have hnames : ∀ n, n ∈ names (toHostLog (l ++ (closeEntries now.val adv fresh expired cause r).map
        (closeEv (slotRecordId at_ row) (endsToPair row.ends)))) → n ∈ names (toHostLog l) := by
      intro n hn
      rw [toHostLog_append, hhost, TcpLayerTopRecoverable.names_append, List.mem_append] at hn
      rcases hn with hn | hn
      · exact hn
      · have hn_eq := names_conns hn
        rw [hn_eq]; exact hnm
    have hback : ∀ j r' c, ActiveRowInc mem laws
        (raiseFlags row1 { s with rows := back (some row1) })
        (csAppend cs (slotRecordId at_ row) pre inc ((closeEntries now.val adv fresh expired cause r).map Ev.entry))
        (l ++ (closeEntries now.val adv fresh expired cause r).map
          (closeEv (slotRecordId at_ row) (endsToPair row.ends))) j r' c →
        j ≠ at_ ∧ slotRecordId j r' ≠ slotRecordId at_ row ∧ ActiveRowInc mem laws s cs l j r' c := by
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

/-- **A tick that closes a live row keeps `TcpTopRel`.** -/
theorem tick_close_rel_with_timing {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {at_ : Usize} {row row1 : conn.Conn Bf Rn} {now : U64}
    {back : Option (conn.Conn Bf Rn) → Rw}
    {adv fresh expired : Bool} {cause : CloseCause} {r : Report} {crRow : conn.CloseReport}
    (hRel : TcpTopRel mem laws config key s l h)
    {cs : Nat → List (Inc Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (oldNotBefore : NotBeforeInv mem laws s cs l)
    (oldDue : DueInv mem laws s cs l)
    (hnow : s.clock = now)
    (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back))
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
    (hslot1 : ∀ cs, SlotInv laws config key cs l s.clock s.reports_owed s.advice_owed at_ row →
      ∀ (cs' : Nat → List (Inc Msg)) (l' : List (CallsEv Msg)),
        SlotInv laws config key cs' l' s.clock (row1.reports.pending || s.reports_owed)
          (row1.retrans.negative_advice_owed || s.advice_owed) at_ row1)
    (hrfc : ∀ (cs : Nat → List (Inc Msg)) (inc : Inc Msg) (net : Network),
      SlotInv laws config key cs l s.clock s.reports_owed s.advice_owed at_ row →
      (cs (slotRecordId at_ row)).getLast? = some inc →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc →
      network inc.pair = some net →
      EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 tcpEndpointConfig
        inc.agreed (entries inc.log) inc.start.isReopened →
      (∀ x ∈ entries inc.log, x.time ≤ now.val) →
      EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 tcpEndpointConfig
        inc.agreed (entries inc.log ++ closeEntries now.val adv fresh expired cause r)
        inc.start.isReopened ∧
      NoPendingEndpointObligations tcpEndpointConfig inc.agreed
        (entries inc.log ++ closeEntries now.val adv fresh expired cause r)
        inc.start.isReopened ∧
      RetransmittedOnExpiry inc.agreed
        (entries inc.log ++ closeEntries now.val adv fresh expired cause r) ∧
      ActiveOpenSentOk net inc.agreed
        (entries inc.log ++ closeEntries now.val adv fresh expired cause r)) :
    TcpTopRel mem laws config key (raiseFlags row1 { s with rows := back (some row1) })
      (l ++ (closeEntries now.val adv fresh expired cause r).map
        (closeEv (slotRecordId at_ row) (endsToPair row.ends))) h ∧
    (tcpHostForm config.receive_bytes key).At now.val
      ((closeEntries now.val adv fresh expired cause r).map
        (closeEv (slotRecordId at_ row) (endsToPair row.ends))) ∧
    (∀ e ∈ (closeEntries now.val adv fresh expired cause r).map
        (closeEv (slotRecordId at_ row) (endsToPair row.ends)),
      (tcpHostForm config.receive_bytes key).Own e) ∧
    ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog (l ++ (closeEntries now.val adv fresh expired cause r).map
        (closeEv (slotRecordId at_ row) (endsToPair row.ends)))) cs' ∧
      RowsInv mem laws config key (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ (closeEntries now.val adv fresh expired cause r).map
        (closeEv (slotRecordId at_ row) (endsToPair row.ends))) ∧
      NotBeforeInv mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ (closeEntries now.val adv fresh expired cause r).map
        (closeEv (slotRecordId at_ row) (endsToPair row.ends))) ∧
      DueInv mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ (closeEntries now.val adv fresh expired cause r).map
        (closeEv (slotRecordId at_ row) (endsToPair row.ends))) ∧
      (∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) ∧
      OnTime (tcpHostForm config.receive_bytes key) l
        ((closeEntries now.val adv fresh expired cause r).map
          (closeEv (slotRecordId at_ row) (endsToPair row.ends))) now.val now.val :=
  tick_close_rel_of_cs hRel hR hRows oldNotBefore oldDue hnow hslot hmut hft
    hgen hends hbound hreset hst hcr hclose hpend hurg hurgr hicmp habandoned hr1 hcause notHard hslot1
    (hrfc cs)

theorem tick_close_rel {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {at_ : Usize} {row row1 : conn.Conn Bf Rn} {now : U64}
    {back : Option (conn.Conn Bf Rn) → Rw}
    {adv fresh expired : Bool} {cause : CloseCause} {r : Report} {crRow : conn.CloseReport}
    (hRel : TcpTopRel mem laws config key s l h)
    {cs : Nat → List (Inc Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (oldNotBefore : NotBeforeInv mem laws s cs l)
    (oldDue : DueInv mem laws s cs l)
    (hnow : s.clock = now)
    (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back))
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
    (hslot1 : ∀ cs, SlotInv laws config key cs l s.clock s.reports_owed s.advice_owed at_ row →
      ∀ (cs' : Nat → List (Inc Msg)) (l' : List (CallsEv Msg)),
        SlotInv laws config key cs' l' s.clock (row1.reports.pending || s.reports_owed)
          (row1.retrans.negative_advice_owed || s.advice_owed) at_ row1)
    (hrfc : ∀ (cs : Nat → List (Inc Msg)) (inc : Inc Msg) (net : Network),
      SlotInv laws config key cs l s.clock s.reports_owed s.advice_owed at_ row →
      (cs (slotRecordId at_ row)).getLast? = some inc →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc →
      network inc.pair = some net →
      EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 tcpEndpointConfig
        inc.agreed (entries inc.log) inc.start.isReopened →
      (∀ x ∈ entries inc.log, x.time ≤ now.val) →
      EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 tcpEndpointConfig
        inc.agreed (entries inc.log ++ closeEntries now.val adv fresh expired cause r)
        inc.start.isReopened ∧
      NoPendingEndpointObligations tcpEndpointConfig inc.agreed
        (entries inc.log ++ closeEntries now.val adv fresh expired cause r)
        inc.start.isReopened ∧
      RetransmittedOnExpiry inc.agreed
        (entries inc.log ++ closeEntries now.val adv fresh expired cause r) ∧
      ActiveOpenSentOk net inc.agreed
        (entries inc.log ++ closeEntries now.val adv fresh expired cause r)) :
    TcpTopRel mem laws config key (raiseFlags row1 { s with rows := back (some row1) })
      (l ++ (closeEntries now.val adv fresh expired cause r).map
        (closeEv (slotRecordId at_ row) (endsToPair row.ends))) h ∧
    (tcpHostForm config.receive_bytes key).At now.val
      ((closeEntries now.val adv fresh expired cause r).map
        (closeEv (slotRecordId at_ row) (endsToPair row.ends))) ∧
    (∀ e ∈ (closeEntries now.val adv fresh expired cause r).map
        (closeEv (slotRecordId at_ row) (endsToPair row.ends)),
      (tcpHostForm config.receive_bytes key).Own e) ∧
    ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog (l ++ (closeEntries now.val adv fresh expired cause r).map
        (closeEv (slotRecordId at_ row) (endsToPair row.ends)))) cs' ∧
      RowsInv mem laws config key (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ (closeEntries now.val adv fresh expired cause r).map
        (closeEv (slotRecordId at_ row) (endsToPair row.ends))) ∧
      NotBeforeInv mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ (closeEntries now.val adv fresh expired cause r).map
        (closeEv (slotRecordId at_ row) (endsToPair row.ends))) ∧
      DueInv mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ (closeEntries now.val adv fresh expired cause r).map
        (closeEv (slotRecordId at_ row) (endsToPair row.ends))) ∧
      ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n := by
  obtain ⟨hRel', hAt, hOwn, cs', hR', hRows', hnb', hdue', hne, _⟩ :=
    tick_close_rel_with_timing hRel hR hRows oldNotBefore oldDue hnow hslot hmut hft
      hgen hends hbound hreset hst hcr hclose hpend hurg hurgr hicmp habandoned hr1 hcause notHard hslot1 hrfc
  exact ⟨hRel', hAt, hOwn, cs', hR', hRows', hnb', hdue', hne⟩

#print axioms tick_close_rel_of_cs
#print axioms tick_close_rel_with_timing
#print axioms tick_close_rel

end

end TcpLayerTopTimersTickCloseRel
