import TcpLayerTopHandshakeSynSentZeroMss
import TcpLayerStepClock
import TcpLayerTopHandshakeSynSentZeroMssTrace
import TcpLayerTopHandshakeSynSentResetStep
import TcpLayerTopTimersTickCloseRel
import TcpLayerTopTimersTickCloseIdle
import TcpLayerTopDataGeneralGoReactCongFrames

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
open TcpLayerTopTimersTickCloseRel
open TcpLayerTopAssembly
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopDataGeneralRx (rxRcvNxt rxRcvWnd)
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
open TcpLayerTopHandshakeSynRecvRstObs (rstHeld rstHeld_ok)
open TcpLayerTopHandshakeSynRecvRstRfc (rstTx)
open TcpLayerTopHandshakeSynRecvArmRstItem (rstStamp rstMore)

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynSentZeroMssAbort

section

variable {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- `TcpLayerTopTimersTickCloseRel.tick_close_rel_with_timing` with the RFC facts
of the grown log asked only of the record logs `cs` the call names (`hrfc`), so a
caller that knows that record's last log (here: the log the reset step left)
can give them. -/
theorem close_rel_of_records {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv}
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
    incarnation.keep_alive_at := seq.FAR,
    incarnation.user_timeout_at := seq.FAR,
    incarnation.keep_alive_owed := conn.KeepAlive.No,
    reopen := TcpLayerTopCloseSpec.reopenStateNoneVal,
    reports := { c.reports with close := conn.CloseReport.Aborted, pending := true } }

/-- The row `arrive.Conn.reset` leaves is a well-formed closed slot. -/
theorem reset_slot_inv {cs cs' : Nat → List (Inc Msg)} {l l' : List (CallsEv Msg)} {slot : Usize}
    {clk : U64} {ro ao ro' ao' : Bool} {row : conn.Conn Bf Rn} {cm : U8}
    (old : SlotInv laws config key cs l clk ro ao slot row)
    (tuple : HasFourTuple row.state) (reset : row.reset = .None)
    (hro : ro' = false → (resetRow row cm).reports.pending = false)
    (hao : ao' = false → (resetRow row cm).retrans.negative_advice_owed = false)
    (sound : ColdMaskSound (resetRow row cm))
    (deferred : (cm.val &&& conn.COLD_DEFERRED.val) = 0) :
    SlotInv laws config key cs' l' clk ro' ao' slot (resetRow row cm) := by
  have recv := old.slot_wf.recv_ring
  have send := old.slot_wf.send_ring
  exact TcpLayerTopTimersTickCloseSlot.slotInv_closed old tuple rfl old.row_now_le
    hro hao sound rfl rfl rfl rfl
    (TcpLayerTopTimersTickCloseRow.ringWf_cleared recv)
    (TcpLayerTopTimersTickCloseRow.ringWf_cleared send)
    (TcpLayerTopTimersTickCloseRow.runsInv_cleared _ _ _ _)
    (TcpLayerTopTimersTickCloseRow.runsInv_cleared _ _ _ _)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by change TcpLayerTopCloseSpec.resetOwes row.reset = (match row.reset with
      | .None => false | .Owed .. => true); rw [reset]; rfl)
    rfl deferred rfl rfl rfl rfl

end

/-! ## Facts the zero-MSS `<SYN,ACK>` branch reads -/

/-- RFC 9293 §3.10.7.3 in SYN-SENT for a `<SYN,ACK>` without RST: the segment is
dropped with a reset (an unacceptable ACK, or `noSendRoom`), or processed. -/
theorem action_of_actionOk_synSent_synAck (cfg : LocalConfig) (a : Agreed) (p : List Event)
    (x : Rx) (hph : phase a p = .synSent) (hack : x.seg.header.flags.ack = true)
    (hrst : x.seg.header.flags.rst = false) (hsyn : x.seg.header.flags.syn = true)
    (h : ActionOk cfg a p x) : x.d.action = .process ∨ x.d.action = .replyRst := by
  unfold ActionOk at h
  simp only [hph, hack, hrst, hsyn, Bool.and_false, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, true_and] at h
  by_cases hbad : le32 x.seg.header.ack ((sndState a p).iss.getD 0) = true ∨
      lt32 (sndState a p).nxt x.seg.header.ack = true
  · rw [ite_eq_left hbad] at h
    exact Or.inr h
  · rw [ite_eq_right hbad] at h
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
    (hm : RowMatchesInc lwB lwE l nm row inc) (hft : HasFourTuple row.state)
    (hnet : network inc.pair = some net)
    (hackSet : x.seg.header.flags.ack = true)
    (hends : o.ends = row.ends) (htos : o.tos = 0#u8) (hhop : o.hop_limit = none)
    (hpres : o.ts_present = present) (hval : o.ts_val = 0#u32) (hecr : o.ts_ecr = ecr)
    (hseq : x.seg.header.ack = UInt32.ofNat o.seq.val) (hak : o.ack = 0#u32)
    (hfl : o.flags = arrive.RST)
    (hdp : x.seg.header.dstPort = inc.pair.localSocket.port)
    (hsp : x.seg.header.srcPort = inc.pair.remoteSocket.port) :
    OwedItemMatches o (.conn inc.pair.localSocket.address inc.pair.remoteSocket.address
      (rstTx net x.seg t (rstStamp present ecr) held) { rstMore inc x m with diffserv := 0 }) := by
  have hinfo := TcpLayerTopCloseHelpers.network_of_endsToPair (hm.pair_eq hft)
  have hnet_eq : net = (match row.ends.network with
      | .V4 l r => TcpProtoSpec.Network.ipv4 l.bv r.bv
      | .V6 l r => TcpProtoSpec.Network.ipv6 l.bv r.bv) := by
    rw [hinfo.1] at hnet; exact Option.some.inj hnet.symm
  rw [TcpLayerTopHandshakeSynRecvRstRfc.rstTx_of_ack net x.seg t (rstStamp present ecr) held hackSet]
  have hf := TcpLayerTopHandshakeSynRecvRstRfc.replyRstTx_fields net x.seg t (rstStamp present ecr) held
  unfold OwedItemMatches
  rw [hends]
  dsimp only
  refine ⟨hinfo.2.1, hinfo.2.2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [htos]; rfl
  · intro v hv
    rw [hhop] at hv
    cases hv
  · rw [hf.1, hdp, hinfo.2.2.2.1]
  · rw [hf.2.1, hsp, hinfo.2.2.2.2.1]
  · rw [hf.2.2.1, hseq]
  · rw [hf.2.2.2.1, hak]; rfl
  · rw [hf.2.2.2.2.1, hfl, show arrive.RST = 4#u8 by unfold arrive.RST; rfl]; rfl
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

/-- The native zero-MSS `<SYN,ACK>` branch of `arrive.Conn.arrive_syn_sent`: ACK
set and acceptable (`SND.UNA < SEG.ACK =< SND.NXT`), no RST, a SYN, an effective
send MSS of zero, and room in the reset ring. -/
def SynSentZeroSynAckGuard {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
    (laws : TcpStorageLaws mem) (s : Tcp M Bf Rn Rw Ow Ls) (row : conn.Conn Bf Rn)
    (decoded : fictionet_proto_tcp.segment.Decoded) : Prop :=
  ((decoded.fields.flags &&& arrive.ACK) != 0#u8) = true ∧
  ((decoded.fields.flags &&& arrive.RST) != 0#u8) = false ∧
  ((decoded.fields.flags &&& arrive.SYN) != 0#u8) = true ∧
  (∀ ack, seq.lift_seq row.send.una decoded.fields.acknowledgment = ok ack →
    ((ack <= row.send.iss) || (ack > row.send.max)) = false) ∧
  arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst row decoded.options.mss
    (core.option.Option.is_some decoded.options.timestamps) = ok 0#u64 ∧
  s.owed_len.val < ((owedLaw laws).view s.owed).length

/-- A quiet SYN-SENT row whose SYN was sent takes a `<SYN,ACK>` with an acceptable
ACK that leaves no send room: RFC 9293 §3.10.7.3 with `noSendRoom` (§3.7.1).
`<SEQ=SEG.ACK><CTL=RST>` is queued and the row is reset; the record's log gains
the segment and the reset (`connRstOwe`), then the abort in response to the
segment (`.wire (.closed t .abort)`, `synSentNoRoomAbort`) and its `.aborted`
report. `hpath`: the row's path MSS leaves room past the Timestamps option. -/
theorem arrive_synSent_zeroMss_synAck {M Bf Rn Rw Ow Ls : Type}
    {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} {at_ : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (rel : TcpTopRel mem laws config key s l h) (target : TargetsRow mem s b at_ row hasFin)
    (state : row.state = .SynSent) (sent : row.send.iss.val < row.send.max.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
      row.timers.wake < seq.FAR))
    (hpath : 12 < row.send_cold.path_mss.val)
    (controls : ∀ {proto dg src dst net bytes decoded},
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      SynSentZeroSynAckGuard laws s row decoded) :
    ArriveObl mem laws config key s l h now b := by
  refine TcpLayerTopDataPhaseSelect.arrive_selected_of_general_step_unicast rel target ?_
  intro proto dg src dst net bytes sy ce base effective r t prelude hb addresses netRead datagram
    unicast synsRead _ baseObservation baseRel clock selected
  obtain ⟨p, packet, source, destination, selectedNet, selectedBytes, decoded, selectedSyns,
    input, addr, network, data, decode, syns, ignore, find, slot, _⟩ := selected
  have sameDatagram : packet = dg := by
    have equal := input.symm.trans hb
    cases equal
    rfl
  subst packet
  rw [addresses] at addr
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj addr)
  rw [netRead] at network
  obtain rfl := Option.some.inj (TcpLayerArrive.ok_inj network)
  rw [datagram] at data
  obtain rfl := TcpLayerArrive.ok_inj data
  rw [synsRead] at syns
  obtain rfl := TcpLayerArrive.ok_inj syns
  have fourTuple : HasFourTuple row.state := by rw [state]; trivial
  obtain ⟨cs, reads, rows, notBefore, due⟩ := baseRel.witness
  obtain ⟨inc, last, matched, _⟩ :=
    TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc rows slot fourTuple
  obtain ⟨init, list⟩ := List.getLast?_eq_some_iff.mp last
  obtain ⟨_, _, _, dataFits, _⟩ := TcpLayerTopDataTake.decode_received_ok_bounds net bytes decoded decode
  obtain ⟨sg, segment, _, ackBits, flags, _, _, _, _, _⟩ :=
    TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes dataFits
  have notIgnored : syn_ignored sg.flags sy net = ok false := by rw [flags]; exact ignore
  obtain ⟨ackSet, noRst, synSet, acceptable, zero, originalRoom⟩ :=
    controls hb addresses netRead datagram decode
  rw [← flags] at ackSet noRst synSet
  rw [← ackBits] at acceptable
  obtain ⟨spec, received, _, optionsRep, dataEq, _, _, _, _, textEq, stampsEq, flagSpec, seqSpec, specAck, _,
    sourcePort, destPort⟩ := decode_received_ok_spec_facts decode segment
  have textBound : sg.text.val < 4294967296 := by
    have := TcpLayerTopCloseArriveTwClassify.seg_text_le_65535 received dataEq textEq
    omega
  have zeroAt : ∀ (n : U64) (o : Bool), arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := n, owes := o }
      decoded.options.mss (core.option.Option.is_some sg.stamps) = ok 0#u64 := by
    intro n o
    rw [TcpLayerTopHandshakeSynSentZeroMss.send_mss_for_frame, stampsEq,
      TcpLayerTopHandshakeSynSentZeroMss.isSome_map]
    exact zero
  have wireAck : spec.header.flags.ack = ((sg.flags &&& arrive.ACK) != 0#u8) := by
    rw [flagSpec]
    exact TcpLayerArrive.ok_inj ((TcpLayerArrive.has_ack sg.flags).symm.trans
      (TcpLayerTopCloseArriveSpec.arrive_has_spec sg.flags arrive.ACK))
  have wireRst : spec.header.flags.rst = ((sg.flags &&& arrive.RST) != 0#u8) := by
    rw [flagSpec]
    exact TcpLayerArrive.ok_inj ((TcpLayerArrive.has_rst sg.flags).symm.trans
      (TcpLayerTopCloseArriveSpec.arrive_has_spec sg.flags arrive.RST))
  have wireSyn : spec.header.flags.syn = ((sg.flags &&& arrive.SYN) != 0#u8) := by
    rw [flagSpec]
    exact TcpLayerArrive.ok_inj ((TcpLayerArrive.has_syn sg.flags).symm.trans
      (TcpLayerTopCloseArriveSpec.arrive_has_spec sg.flags arrive.SYN))
  obtain ⟨destEq, sourceEq, networkMatch⟩ :=
    find_for_conn_ends mem base net _ _ at_ row find slot fourTuple
  have reverseNetwork : NetMatches net row.ends.network := by
    cases first : net <;> cases second : row.ends.network <;>
      rw [first, second] at networkMatch <;> unfold NetMatches at networkMatch ⊢ <;>
      first | exact False.elim networkMatch | exact ⟨networkMatch.2.symm, networkMatch.1.symm⟩
  obtain ⟨_, _, _, addrRead, matchedNet, _, _, families⟩ := dg_addresses_ok dg
  rw [addresses] at addrRead
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj addrRead)
  rw [netRead] at matchedNet
  obtain rfl := Option.some.inj (TcpLayerArrive.ok_inj matchedNet)
  have source : (TcpSegmentRfc.netOf net).localAddress = toAddr src := by
    rcases families with ⟨a, b, rfl, rfl, rfl⟩ | ⟨a, b, rfl, rfl, rfl⟩ <;> rfl
  obtain ⟨remoteAddr, localAddr, pairNetwork⟩ :=
    pair_addrs_and_network_of_match families reverseNetwork
  have pair := matched.pair_eq fourTuple
  rw [pair] at remoteAddr localAddr pairNetwork
  let x : Rx :=
    { t := t
      bytes := tcpOcts bytes.val
      arrival := dgArrival dg net spec
      d :=
        { rcvNxt := rxRcvNxt row
          rcvWnd := rxRcvWnd row
          inWindow := spec.isSyn
          tsVal := none
          invalidate := false
          verdict := .outsideWindow
          action := .replyRst
          ceHonored := false
          queued := ((receiveState inc.agreed inc.proto).map (·.queued)).getD []
          rstEcho := if spec.header.flags.rst then (spec.tsValues.map (·.2)).head? else none } }
  let m : RecvMore := { localAddress := toAddr dst, ipOptions := [] }
  have reading : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)) := by
    rw [hb, remoteAddr, localAddr]
    refine (below_transport_exact h proto dg addresses netRead datagram).trans ?_
    simp only [Rx.input, x, m, dgArrival, source]
  have ports : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧ m.localAddress = inc.pair.localSocket.address := by
    refine ⟨?_, ?_, localAddr.symm⟩
    · show spec.header.dstPort = inc.pair.localSocket.port
      rw [← pair, destPort, ← destEq]
      cases row.ends.network <;> rfl
    · show spec.header.srcPort = inc.pair.remoteSocket.port
      rw [← pair, sourcePort, ← sourceEq]
      cases row.ends.network <;> rfl
  obtain ⟨noIgnore, localAdmitted⟩ := syn_ignored_false_facts synsRead notIgnored flagSpec
  have heldPair := (TcpLayerTopHandshakeArriveDispatch.mem_held_tcbs_iff reads rows inc.pair).mpr
    ⟨at_, row, slot, fourTuple, pair⟩
  have dispatch : Lookup.Dispatch (held cs (toHostLog (l ++ prelude))) inc.pair x.arrival (.tcb inc.pair) :=
    ⟨by
      unfold Lookup.discardsIngress discardsBroadcast
      refine Bool.or_eq_false_iff.mpr ⟨?_, noIgnore⟩
      show (dgArrival dg net spec).broadcastDestination = false
      unfold dgArrival
      cases net <;> exact unicast, rfl, heldPair⟩
  have bound := (rows.slot_wf at_ row slot).connected fourTuple
  have cycle := bound.iss_min
  have issUna := bound.iss_le_una
  have unaNext := bound.una_le_next
  have nextMax := bound.next_le_max
  have maxLimit := bound.max_lt_limit
  have flight := bound.send_room
  have cycleValue : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; rfl
  rw [cycleValue] at cycle
  have limit : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; rfl
  have unaLimit : row.send.una.val < 2 ^ 62 := by rw [limit] at maxLimit; omega
  have una := (rows.syn_una_iss_sync at_ row slot fourTuple).1 (Or.inl state)
  have maxBound := ((rows.pre_sync_clean at_ row slot).2.2 state).2.2.1
  have maxEq : row.send.max.val = row.send.iss.val + 1 := by omega
  -- The native arrival: the row is reset and the reply is `<SEQ=SEG.ACK><CTL=RST>`.
  obtain ⟨ackL, lifted, _⟩ := ok_of_spec (lift_seq_spec row.send.una sg.ack unaLimit)
  have inRange := acceptable ackL lifted
  have accepts : ((row.send.una < ackL) && (ackL <= row.send.max)) = true := by
    have inRange' := inRange
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at inRange'
    change (¬ ackL.val ≤ row.send.iss.val) ∧ ¬ row.send.max.val < ackL.val at inRange'
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    change row.send.una.val < ackL.val ∧ ackL.val ≤ row.send.max.val
    rw [una]
    omega
  have notSynRecv : ({ row with owes := true } : conn.Conn Bf Rn).state ≠ .SynReceived := by
    change row.state ≠ .SynReceived
    rw [state]
    intro impossible
    cases impossible
  obtain ⟨cm0, resetRun0, -, -⟩ := TcpLayerTopCloseArriveSyncSpec.reset_sync_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    { row with owes := true } notSynRecv
  have nativeArrive := TcpLayerTopHandshakeSynSentProcessStep.arrive_syn_sent_zeroMss_synAck_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted sg bytes 0#u8
    ackL ackSet lifted inRange accepts noRst synSet (zeroAt row.now true)
  rw [resetRun0, bind_ok, TcpLayerTopHandshakeSynSentProcessStep.reset_for_ack_spec sg ackSet noRst,
    bind_ok] at nativeArrive
  have phaseSent := TcpLayerTopHandshakeSynSentDropStep.phase_synSent_of_row matched state sent
  have hours : TcpLayerUser.connSynTimestampOffer row = true → ourTsOffered inc.proto = true :=
    TcpLayerTopHandshakeSynSentZeroMss.ourTsOffered_of_row matched state phaseSent
  have hseqX : x.seg.header.seq = UInt32.ofNat sg.seq.val := seqSpec
  have hackX : x.seg.header.ack = UInt32.ofNat sg.ack.val := specAck
  have hflagX : x.seg.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val := flagSpec
  have ackOn : x.seg.header.flags.ack = true := wireAck.trans ackSet
  have rstOff : x.seg.header.flags.rst = false := wireRst.trans noRst
  have synOn : x.seg.header.flags.syn = true := wireSyn.trans synSet
  have clean := (rows.pre_sync_clean at_ row slot).2.2 state
  obtain ⟨act, actOk, -, replied, -, processed⟩ := TcpLayerTopHandshakeSynSentClassify.classify_synSent
    config.receive_bytes key matched decoded sg bytes 0#u8 _ x state sent
    (by omega) (by rw [cycleValue]; exact cycle) (by have := maxLimit; rw [limit] at this ⊢; omega)
    una clean.1 clean.2.2.2.2 hseqX hackX hflagX textEq textBound (Slice.len bytes) optionsRep segment
    hpath hours nativeArrive
  have actCases : act = .process ∨ act = .replyRst :=
    action_of_actionOk_synSent_synAck _ inc.agreed inc.proto { x with d := { x.d with action := act } }
      phaseSent ackOn rstOff synOn actOk
  have isRst : act = .replyRst := by
    rcases actCases with isProc | isRst
    · cases (processed isProc).1
    · exact isRst
  subst isRst
  have action : ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x := actOk
  have abort : synSentNoRoomAbort inc.agreed inc.proto x := by
    rcases (replied rfl).2 with same | ⟨_, ab⟩
    · have closedState := congrArg (fun c : conn.Conn Bf Rn => c.state) same
      change conn.State.Closed = row.state at closedState
      rw [state] at closedState
      cases closedState
    · exact ab
  have outside : x.d.inWindow = x.seg.isSyn := rfl
  have challenge : ChallengeArrivalOk (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig
      inc.agreed (entries inc.log) x := by
    simp [ChallengeArrivalOk, x]
  have echo : if x.seg.header.flags.rst then OptionChoice (x.seg.tsValues.map (·.2)) x.d.rstEcho
      else x.d.rstEcho = none := by
    dsimp only [x, Rx.seg, dgArrival]
    by_cases reset : spec.header.flags.rst = true
    · simpa only [reset, ↓reduceIte] using
        TcpLayerTopDataGeneralRxRecv.optionChoice_head (spec.tsValues.map (·.2))
    · simp only [reset, Bool.false_eq_true, ↓reduceIte]
  have returnRoute : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood := by
    change false = true → _
    intro impossible
    cases impossible
  have receivedInput : ∀ n, HostForm.network inc.pair = some n → Received n x.bytes (.accept x.seg) := by
    intro n same
    rw [pairNetwork] at same
    cases same
    exact received
  have readAction : ∀ n, HostForm.network inc.pair = some n →
      if discardsSyn x.arrival || (x.seg.header.flags.syn && n.localGroup) then
        x.d.action = .dropSilent else ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x := by
    intro n found
    rw [pairNetwork] at found
    cases found
    have kept : discardsSyn x.arrival = false := noIgnore
    have unicast : (x.seg.header.flags.syn && (netSwap (TcpSegmentRfc.netOf net)).localGroup) = false :=
      localAdmitted
    simp only [kept, unicast, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    exact action
  obtain ⟨nativeClock, _, nativeTime, _, _⟩ :=
    TcpLayerStepClock.step_clock_spec mem base effective
  have clockAtMax : nativeClock.val = max effective.val base.clock.val :=
    nativeTime.trans (Nat.max_comm _ _)
  have callTime : nativeClock.val = t := by
    rw [clockAtMax, baseRel.clock_inv.clock_eq]
    exact clock
  have oldClock : row.now.val ≤ nativeClock.val :=
    (baseRel.clock_inv.row_now_le at_ row slot).trans (by rw [clockAtMax]; exact Nat.le_max_right _ _)
  have quietAtClock : ¬ (row.timers.wake ≤ nativeClock ∧ row.timers.wake < seq.FAR) := by
    rintro ⟨due, finite⟩
    have dueTime : row.timers.wake.val ≤ nativeClock.val := due
    rw [callTime] at dueTime
    exact quiet ⟨dueTime, finite⟩
  have nativeFind : Tcp.find_for mem { base with clock := nativeClock } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_) :=
    TcpLayerTopDataTake.find_for_congr mem base _ net _ _ rfl (fun _ => rfl) _ find
  have notTimeWait : row.state ≠ .TimeWait := by
    rw [state]
    intro impossible
    cases impossible
  have far : ¬ (nativeClock = seq.FAR ∧ row.incarnation.tw_at_far = true) := by
    rintro ⟨_, flag⟩
    have twFar : row.incarnation.tw_at_far = false := (notBefore.time_wait_only at_ row slot notTimeWait).2
    rw [twFar] at flag
    cases flag
  have room : base.owed_len.val < ((owedLaw laws).view base.owed).length := by
    cases ce
    · have eq := baseObservation.1.1
      have owedEq : base.owed = s.owed :=
        (congrArg (fun host : Tcp M Bf Rn Rw Ow Ls => host.owed) eq).trans (by split <;> rfl)
      have lenEq : base.owed_len = s.owed_len :=
        (congrArg (fun host : Tcp M Bf Rn Rw Ow Ls => host.owed_len) eq).trans (by split <;> rfl)
      rw [owedEq, lenEq]
      exact originalRoom
    · have eq := baseObservation.1
      subst base
      exact originalRoom
  have geometry := baseRel.clock_inv
  obtain ⟨after, closed, rowsFinal, ends, present, ecr, tos, hop, item, closedRun, _, take, frame,
    count, atRow, other, ⟨cap, len, older, queuedItem⟩, endRead, _, resetMarks, itemEnds,
    itemTos, itemHop, itemPresent, itemStamp, itemEcho, itemSeq, itemAck, itemFlags⟩ :=
    TcpLayerTopHandshakeSynSentProcessStep.take_general_synSent_zeroMss_synAck
      mem laws base net bytes sy ce effective decode segment notIgnored nativeFind slot state sent
      clockAtMax oldClock quietAtClock far unaLimit una ackSet noRst synSet acceptable
      (zeroAt nativeClock true)
      geometry.owed_cap_pos geometry.owed_cap_ok geometry.owed_start_lt room
  -- The reset row.
  let replyRow : conn.Conn Bf Rn := { row with now := nativeClock, owes := true }
  have replyNotSynRecv : replyRow.state ≠ .SynReceived := by
    change row.state ≠ .SynReceived
    rw [state]
    intro impossible
    cases impossible
  obtain ⟨cm, resetRun, deferred, sound⟩ := TcpLayerTopCloseArriveSyncSpec.reset_sync_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    replyRow replyNotSynRecv
  have closedEq : closed = resetRow replyRow cm := TcpLayerArrive.ok_inj (closedRun.symm.trans resetRun)
  subst closedEq
  obtain ⟨tosZero, hopNone⟩ := resetMarks.1 (Or.inl rfl)
  have endMatch : ends = row.ends :=
    TcpLayerArrive.ok_inj (endRead.symm.trans (ends_of_eq_row_ends reverseNetwork
      sourceEq.symm destEq.symm))
  let hold := rstHeld inc.agreed (inc.proto ++ [.received x])
  let more : SendMore := { rstMore inc x m with diffserv := 0 }
  have itemMatches := owedItem_rstTx_closed item x m t present ecr hold matched fourTuple pairNetwork
    ackOn (itemEnds.trans endMatch) (itemTos.trans tosZero) (itemHop.trans hopNone) itemPresent
    itemStamp itemEcho (by rw [itemSeq]; exact hackX) itemAck itemFlags ports.1 ports.2.1
  have stampEcho : x.seg.header.flags.ack = false → ∀ e, rstStamp present ecr = some e →
      e ∈ x.seg.tsValues.map (·.1) := fun hack => by rw [ackOn] at hack; cases hack
  have noPeer := TcpLayerTopHandshakeSynSentDropRow.peerSyn_none_of_synSent state matched
  have notCrossing :=
    TcpLayerTopHandshakeSynSentDropSpec.crossingSynAck_false_of_peerSyn_none noPeer x
  have receive := TcpLayerTopHandshakeSynSentRecv.recvOk_preSync_np _ _ inc.agreed inc.proto x
    noPeer (by change RxAction.replyRst ≠ .process; decide)
    (receivedInput _ pairNetwork) echo rfl rfl rfl rfl rfl
    (readAction _ pairNetwork) rfl outside
  have phaseStarted : phase inc.agreed inc.proto ≠ .start := by rw [phaseSent]; decide
  have reports : (row.reports.pending || base.reports_owed) = base.reports_owed := by
    cases pending : base.reports_owed
    · rw [baseRel.host_queue.reports_owed_sound pending at_ row slot]; rfl
    · exact Bool.or_true _
  have advice : (row.retrans.negative_advice_owed || base.advice_owed) = base.advice_owed := by
    cases pending : base.advice_owed
    · rw [baseRel.host_queue.advice_owed_sound pending at_ row slot]; rfl
    · exact Bool.or_true _
  have ip := TcpLayerTopDataReclaim.abortRstMore_ipFields tcpEndpointConfig
    inc.pair.localSocket.address (entries inc.log ++ [.received x m])
  have pendingAtUna : row.send.una.val < row.send.max.val →
      outstanding (sndState inc.agreed inc.proto) (UInt32.ofNat row.send.una.val) = true := by
    intro _
    obtain ⟨iss, sndUna, sndNext, _⟩ := matched.snd_sync fourTuple sent
    have positive : 0 < ((sndState inc.agreed inc.proto).nxt - (sndState inc.agreed inc.proto).una).toNat := by
      rw [sndNext, sndUna, una, maxEq, UInt32.toNat_sub]
      simp only [TcpLayerArrive.ofNat32, Nat.reducePow]
      omega
    unfold outstanding inRange32
    rw [iss, sndUna]
    have dist : SerialArithmetic.distance SerialArithmetic.tcpBits
        (UInt32.ofNat row.send.una.val).toNat (UInt32.ofNat row.send.una.val).toNat = some 0 := by
      unfold SerialArithmetic.distance SerialArithmetic.Valid SerialArithmetic.modulus SerialArithmetic.tcpBits
      have bound := (UInt32.ofNat row.send.una.val).toNat_lt
      simp; omega
    have presentIss : (some (UInt32.ofNat row.send.iss.val)).isSome = true := rfl
    rw [presentIss, Bool.true_and, dist, Option.any_some, decide_eq_true_eq]
    rwa [← sndUna]
  have timeEq : (tcpHostForm config.receive_bytes key).clock (l ++ prelude) effective = t := clock
  have stateFacts := matched.state_sync fourTuple
  have notTw : timeWait inc.agreed inc.proto = false := by rw [stateFacts.1, state]
  have notLastAck : lastAck inc.agreed inc.proto = false := by rw [stateFacts.2.2.1, state]
  have flightBound : (sndState inc.agreed inc.proto).iss.isSome = true →
      ((sndState inc.agreed inc.proto).nxt - (sndState inc.agreed inc.proto).una).toNat ≤
        2147483648 := by
    intro _
    have sync := matched.snd_sync fourTuple sent
    rw [sync.2.1, sync.2.2.1, UInt32.toNat_sub]
    simp only [TcpLayerArrive.ofNat32, Nat.reducePow]
    omega
  have hostTimes : ∀ e ∈ toHostLog (l ++ prelude), ∀ te, e.time = some te → te ≤ t := by
    intro e member te recorded
    have before := baseRel.clock_inv.host_time_le e member te recorded
    rw [← callTime, clockAtMax]
    exact Nat.le_trans before (Nat.le_max_right _ _)
  obtain ⟨readsRst, -, noPending, protoRst⟩ := TcpLayerTopHandshakeConnRstLog.connRst_hostReads_rstTx
    (stamp := rstStamp present ecr) (hold := hold) (more := more)
    reads matched.in_names list pairNetwork hostTimes rfl matched.not_ended
    matched.not_awaiting_rst matched.not_pending_abort notLastAck notTw matched.no_abort_call
    matched.no_pending_obl phaseStarted flightBound matched.path_room
    (by cases net <;> simp [Network.version, LocalConfig.pathVersion, tcpLocalConfigOf, fixedHeaderLen,
      netSwap, TcpSegmentRfc.netOf]) rfl
    challenge receive rfl stampEcho
    (fun _ => .inr ⟨rfl, TcpLayerTopHandshakeSynSentRecv.tsOkNow_false_of_peerSyn_none _
      (TcpLayerTopHandshakeSynSentDropRow.peerSyn_none_of_synSent state matched)⟩)
      (fun _ h => (h rfl).elim)
    notCrossing ports returnRoute dispatch (rstHeld_ok _ _) rfl ip
  have matchedAfter := TcpLayerTopHandshakeSynSentConnRstRow.rowMatchesInc_snoc_synSent_connRst_rstTx
    (bufLaw laws) (runsLaw laws) (t := t) (row := { row with now := nativeClock }) state
    (TcpLayerTopTimersTickRfc.rmi_now_bump matched oldClock) rfl rfl pendingAtUna noPending
  -- The host between the two halves: the reset queued, the row still in SYN-SENT.
  obtain ⟨finalRead, backFinal, readFinal, mutFinal⟩ := laws.rows.1 rowsFinal at_
  rw [atRow] at readFinal
  obtain rfl := TcpLayerArrive.ok_inj readFinal
  obtain ⟨midCount, midRows⟩ := laws.rows.2.1 rowsFinal at_ _ backFinal mutFinal replyRow
  let sMid : Tcp M Bf Rn Rw Ow Ls :=
    { base with
      clock := nativeClock
      rows := backFinal (some replyRow)
      owed := after.owed
      owed_len := after.owed_len }
  have afterRows : after.rows = rowsFinal := by rw [frame]
  have midAt : mem.fictionet_corelayerRowsSelf_RowsConnInst.row sMid.rows at_ = ok (some replyRow) := by
    show mem.fictionet_corelayerRowsSelf_RowsConnInst.row (backFinal (some replyRow)) at_ = _
    rw [midRows, ite_eq_left rfl]
  have midOther : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row sMid.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row base.rows j := by
    intro j ne
    show mem.fictionet_corelayerRowsSelf_RowsConnInst.row (backFinal (some replyRow)) j = _
    rw [midRows, ite_eq_right ne]
    exact other j ne
  have midCnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count sMid.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count base.rows := midCount.trans count
  have stepA := TcpLayerTopHandshakeConnRstStep.connRst_step_rel_rstTx
    (s' := sMid) (x := x) (m := m) (stamp := rstStamp present ecr) (hold := hold)
    (more := more) (item := item) (ow := true)
    baseRel reads rows notBefore due slot (Or.inl state) list matched phaseStarted pairNetwork
    rfl stampEcho
    (fun _ => .inr ⟨rfl, TcpLayerTopHandshakeSynSentRecv.tsOkNow_false_of_peerSyn_none _
      (TcpLayerTopHandshakeSynSentDropRow.peerSyn_none_of_synSent state matched)⟩)
      (fun _ h => (h rfl).elim)
    notCrossing clock.symm reading ports returnRoute dispatch challenge receive
    (rstHeld_ok _ _) rfl ip clockAtMax rfl cap len room
    older queuedItem (by rw [timeEq]; exact itemMatches) rfl rfl rfl rfl rfl rfl
    midCnt midOther nativeClock oldClock (Nat.le_refl _) midAt
    (fun _ => rfl) (by rw [timeEq]; exact matchedAfter)
  obtain ⟨relA, atA, onTimeA⟩ := stepA
  rw [clock] at relA atA onTimeA
  -- The record logs after the reset half, as the reset step builds them.
  let nm := slotRecordId at_ row
  let specNet := netSwap (TcpSegmentRfc.netOf net)
  let txA := rstTx specNet x.seg t (rstStamp present ecr) hold
  let evA : CallsEv Msg := .connRstOwe t nm inc.pair x m txA more
  let inc2 := TcpLayerTopHandshakeConnRstStep.rstInc inc x m txA more
  let csA : Nat → List (Inc Msg) := fun n => if n = nm then init ++ [inc2] else cs n
  have readsA : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ prelude ++ [evA])) csA := by
    rw [toHostLog_append, TcpLayerTopHandshakeConnRstHost.toHostLog_connRst]
    exact readsRst
  have hproto2' : inc2.proto = (inc.proto ++ [.received x]) ++ [.sent txA] := protoRst
  have hne : x.d.action ≠ .process := by change RxAction.replyRst ≠ .process; decide
  have hinc_mem : inc ∈ cs nm := by rw [list]; simp
  have hquiet_tx := TcpLayerTopHandshakeSynRecvRstObs.quietRst_rstTx specNet x.seg t (rstStamp present ecr) hold
  obtain ⟨howed2, -, -, -, hsnd2⟩ := TcpLayerTopHandshakeSynRecvRstTrace.connRst_after_rstTx specNet
    inc.agreed inc.proto x t (rstStamp present ecr) hold _ rfl matched.no_owed_rst rfl matched.not_ended
  have hsnd1 := TcpLayerTopHandshakeSynSentDropSpec.sndState_snoc_np hne inc.agreed inc.proto
  have hsyns : crossingSyns inc2.proto = false →
      (∀ s1 ∈ ourSyns inc2.proto, ∀ s2 ∈ ourSyns inc2.proto,
        s1.wsValues.isEmpty = s2.wsValues.isEmpty) ∧
      (∀ s1 ∈ peerSyns inc2.proto, ∀ s2 ∈ peerSyns inc2.proto,
        s1.wsValues.isEmpty = s2.wsValues.isEmpty) := by
    rw [hproto2', TcpLayerTopHandshakeSynRecvRstObs.crossingSyns_snoc_quiet _ _ hquiet_tx,
      TcpLayerTopHandshakeSynRecvRstObs.ourSyns_snoc_quiet _ _ hquiet_tx,
      TcpLayerTopTimersSendRfc.peerSyns_snoc_sent,
      TcpLayerTopDataArriveRfcCore.crossingSyns_snoc_nonProcess _ _ hne,
      TcpLayerTopDataRfcRx.ourSyns_snoc_received,
      TcpLayerTopDataArriveRfcCore.peerSyns_snoc_nonProcess _ _ hne notCrossing]
    exact rows.all_syns_ws nm matched.in_names inc hinc_mem
  have hlive : row.state ≠ .Closed := by rw [state]; intro impossible; cases impossible
  have H : TcpLayerTopFrameHost.SlotStep mem laws base sMid cs csA (l ++ prelude) [evA] x.t at_ row
      replyRow init inc inc2 :=
    { slot := slot, at_row := midAt, count := midCnt, other := midOther,
      generation_eq := rfl, cs_nm := list, cs'_nm := ite_eq_left rfl,
      cs'_other := fun n hn => ite_eq_right hn,
      start_eq := rfl, pair_eq := rfl, carried_eq := rfl, agreed_eq := rfl,
      match0 := matched, quiet := TcpLayerTopHandshakeConnRstHost.quietOf_connRst rfl,
      clk_le := by show base.clock.val ≤ nativeClock.val; rw [clockAtMax]; exact Nat.le_max_right _ _,
      reports_owed := fun h0 => h0 }
  have matchedReply : RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ prelude ++ [evA]) nm replyRow inc2 :=
    TcpLayerTopFrameHost.rowMatchesInc_owes true matchedAfter
  have rowsA := TcpLayerTopFrameHostRows.rowsInv_after H reads rows readsA relA.clock_inv
    (TcpLayerTopFrameHostRows.changedRows_now_owes H rows hlive oldClock matchedReply hsyns)
    (TcpLayerTopFrameHost.changedPairs_of_same H rows rfl rfl rfl)
  have notBeforeA := TcpLayerTopFrameHostDue.notBefore_after H rows notBefore
    (TcpLayerTopFrameHostDue.changedNotBefore_now H notBefore oldClock
      (fun htw => by rw [state] at htw; cases htw))
  have dueA := TcpLayerTopFrameHostDue.due_after H rows due
    (TcpLayerTopFrameHostDue.changedDue_now_owes H due (fun _ => rfl)
      (by rw [hproto2']; exact howed2) (by rw [hproto2']; exact hsnd2.trans hsnd1)
      (TcpLayerTopFrameHostDue.noNewAck_snoc_unprocessed (x := x) (tx := txA) rfl
        (by rw [hproto2']; simp) hne))
  -- The abort half: the reset row written back CLOSED.
  obtain ⟨midRead, backMid, readMid, mutMid⟩ := laws.rows.1 sMid.rows at_
  rw [midAt] at readMid
  obtain rfl := TcpLayerArrive.ok_inj readMid
  have midSlot : SlotSome mem sMid at_ replyRow := by
    obtain ⟨n0, hn0, hlt0, _⟩ := slot
    exact ⟨n0, by rw [midCnt]; exact hn0, hlt0, midAt⟩
  have replyTuple : HasFourTuple replyRow.state := fourTuple
  have replyReset : replyRow.reset = .None := rows.live_no_reset at_ row slot hlive
  have midClock : sMid.clock = nativeClock := rfl
  have entriesA : entries inc2.log = entries inc.log ++ [.received x m, .sent txA more] := by
    show entries (TcpLayerTopRecoverable.extendLast { inc with own := inc.own ++ [.entry (.received x m)] }
      (.entry (.sent txA more))).log = _
    rw [TcpLayerTopCloseHelpers.entries_extendLast_entry]
    show entries (inc.carried ++ (inc.own ++ [.entry (.received x m)])) ++ [.sent txA more] = _
    rw [← List.append_assoc, TcpLayerTopDataRfc.entries_snoc_entry]
    simp; rfl
  obtain ⟨relB, atB, -, -, -, -, -, -, -, onTimeB⟩ := close_rel_of_records
    (adv := false) (fresh := false) (expired := false) (cause := .abort) (r := .aborted)
    (crRow := .Aborted) (row1 := resetRow replyRow cm)
    relA readsA rowsA notBeforeA dueA midClock midSlot mutMid replyTuple rfl rfl rfl rfl rfl
    (Or.inr (Or.inl ⟨rfl, rfl⟩)) rfl rfl rfl rfl rfl rfl (Bool.or_false _).symm
    (by intro same; cases same) (fun _ same => by cases same)
    (fun cs0 hold0 cs' l' => reset_slot_inv hold0 replyTuple replyReset
      (fun same => by simp at same) (fun same => (Bool.or_eq_false_iff.1 same).1)
      sound deferred)
    (by
      intro inc' net' _ lastInc rmi netInc traceInc timesInc
      have lastEq : (csA (slotRecordId at_ replyRow)) = init ++ [inc2] := ite_eq_left rfl
      rw [lastEq] at lastInc
      simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
        Option.some.injEq] at lastInc
      subst lastInc
      have netEq : net' = specNet := by
        have samePair : HostForm.network inc2.pair = some specNet := pairNetwork
        rw [samePair] at netInc
        exact (Option.some.inj netInc).symm
      subst netEq
      have stateSync := rmi.state_sync replyTuple
      have replyState : replyRow.state = .SynSent := state
      have twA := stateSync.1
      have laA := stateSync.2.2.1
      rw [replyState] at twA laA
      have phaseReply : phase inc2.agreed inc2.proto = .synSent :=
        TcpLayerTopHandshakeSynSentDropStep.phase_synSent_of_row rmi state sent
      rw [entriesA] at traceInc timesInc
      have shape : entries inc2.log ++ closeEntries nativeClock.val false false false .abort .aborted =
          entries inc.log ++ [.received x m, .sent txA more, .wire (.closed nativeClock.val .abort),
            .report nativeClock.val .aborted] := by
        rw [entriesA]; simp [closeEntries]
      rw [shape]
      have noPend : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
          (entries inc.log ++ [.received x m, .sent txA more]) inc.start.isReopened := by
        rw [← entriesA]; exact noPending
      obtain ⟨t1, t2, -, -, -, t6, t7⟩ := TcpLayerTopHandshakeSynSentZeroMssTrace.noRoomAbort_close_trace
        (tcpLocalConfigOf config.receive_bytes) key specNet 0 tcpEndpointConfig inc.agreed (entries inc.log)
        inc.start.isReopened x m txA more nativeClock.val traceInc noPend timesInc abort
        (by rw [← entriesA]; exact rmi.not_ended) (by rw [← entriesA]; exact rmi.not_awaiting_rst)
        (by rw [← entriesA]; exact phaseReply)
        (by rw [← entriesA]; exact laA) (by rw [← entriesA]; exact twA)
      exact ⟨t1, t2, t6, t7⟩)
  -- The host the Rust leaves reads the same as the one the abort half ends in.
  obtain ⟨finCount, finRows⟩ := laws.rows.2.1 sMid.rows at_ _ backMid mutMid (resetRow replyRow cm)
  have obs : TcpLayerTopDataGeneralDefs.TcpObsEq mem after
      (raiseFlags (resetRow replyRow cm) { sMid with rows := backMid (some (resetRow replyRow cm)) }) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [frame]; rfl
    · show _ = mem.fictionet_corelayerRowsSelf_RowsConnInst.count (backMid (some (resetRow replyRow cm)))
      rw [afterRows, finCount, midCnt, count]
    · intro j
      show _ = mem.fictionet_corelayerRowsSelf_RowsConnInst.row (backMid (some (resetRow replyRow cm))) j
      rw [afterRows, finRows]
      by_cases same : j = at_
      · rw [ite_eq_left same, same, atRow]
      · rw [ite_eq_right same, midOther j same, other j same]
  have related := TcpLayerTopDataGeneralDefs.tcpTopRel_of_obsEq obs relB
  rw [callTime] at related
  rw [callTime] at atB
  rw [callTime] at onTimeB
  refine ⟨at_, after, evA :: (closeEntries t false false false .abort .aborted).map
    (closeEv (slotRecordId at_ replyRow) (endsToPair replyRow.ends)), take, ?_, ?_, ?_⟩
  · simpa only [List.append_assoc, List.singleton_append] using related
  · intro e member te recorded
    rcases List.mem_cons.mp member with rfl | inner
    · exact atA _ (List.mem_singleton_self _) te recorded
    · exact atB e inner te recorded
  · intro recoverable
    have both := onTimeB (onTimeA recoverable)
    simpa only [List.append_assoc, List.singleton_append] using both

#print axioms close_rel_of_records
#print axioms action_of_actionOk_synSent_synAck
#print axioms owedItem_rstTx_closed
#print axioms reset_slot_inv
#print axioms arrive_synSent_zeroMss_synAck

end TcpLayerTopHandshakeSynSentZeroMssAbort
