import TcpLayer.Lemmas.Timers.Tick.Return.Listen.Log
import TcpLayer.Lemmas.Timers.Tick.Return.Listen.Slot
import TcpLayer.Lemmas.Timers.Tick.Return.Events
import TcpLayer.Lemmas.Timers.Tick.Return.Rfc
import TcpLayer.Lemmas.Timers.Tick.Frame.Re
import TcpLayer.Lemmas.Timers.Tick.Host
import TcpLayer.Lemmas.Handshake.SynRecv.ListenRules
import TcpLayer.Lemmas.Handshake.SynRecv.BoundLocal
import TcpLayer.Lemmas.Close.Helpers
import TcpLayer.Lemmas.Data.RelOnTime
/-! # Phase 4 (`TcpLayerTopTimersTickReturnListenStep`): an R2 return to LISTEN keeps `TcpTopRel`

RFC 9293 section 3.10.7.4: a passively opened SYN-RECEIVED connection whose SYN,ACK went
unacknowledged until R2 returns to LISTEN. `Conn::tick` puts the row back in LISTEN
(`listen_again` of the row with the R1 marks, `listenRow`); `settle_listen` finds no other
LISTEN row on an overlapping bound of the port (`hlisten`) and keeps it. The record's log
ends with the R1 negative advice, the R1 report when fresh, the expiry and the deletion
`toListenTimeout`; its next log is `listenAfter inc`.

`return_listen_keep_step`: the host with the LISTEN row written back and the report and advice
flags raised keeps `TcpTopRel` with the log grown by those events (Frame D,
`TcpLayerTopTimersTickFrameRe.rel_of_slot_reincarnate`), all at the host clock and all the
host's own.

`listen_record`: the record's last log, the LISTEN log it carries back, and the log the
return ends, shared by the keep and the close step (`TcpLayerTopTimersTickReturnListenClose`).

The unanswered-probe premise is `hsyn_pa`; SYN transmission chronology is derived from the
row relation. The R1 marks'
cold mask is taken with its soundness for the LISTEN row (`hcold`), which `retransmit_timeout`'s
COLD_RX mark gives.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickSlot
open TcpLayerTopTimersTickFrame
open TcpLayerTopTimersTickLogParts
open TcpLayerTopTimersTickTake
open TcpLayerTopTimersTickHost
open TcpLayerTopTimersTickCalmIdle (IdleKept IdleNoClose)
open TcpLayerTopTimersTickCloseLog (closeEv closeEvs_frame)
open TcpLayerTopTimersTickReads (tickTag)
open TcpLayerTopTimersTickReturnRun
open TcpLayerTopTimersTickRto (clearLimitedTransmit rtoExpiryCount)
open TcpLayerTopTimersTickReturnRows (r1Reports r1Fresh idleKept_eq)
open TcpLayerTopTimersTickReturnReads (endInc csEnd closedTL)
open TcpLayerTopTimersTickReturnEnded (retEntries retAll retAll_close retEntries_quiet
  retEntries_time proj_retEntries)
open TcpLayerTopTimersTickReturnListenLog (listenAfter)
open TcpLayerTopHandshakeSynRecvEndNextListen (listenRow)

set_option autoImplicit false

namespace TcpLayerTopTimersTickReturnListenStep

section

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}


/-- The row an R2 return leaves in LISTEN: `listen_again` of `rowI` with the R1 marks. -/
abbrev listenOf (rowI : conn.Conn Bf Rn) (rs : conn.ReopenState) (cm : U8) : conn.Conn Bf Rn :=
  listenRow { (clearLimitedTransmit rowI) with
    incarnation.retrans := { rowI.retrans with
      retransmissions := rtoExpiryCount rowI, r1_advised := true, negative_advice_owed := true },
    reports := r1Reports rowI, incarnation.cold_mask := cm } rs

/-- The call events of an R2 return of the row `row` in slot `at_` at `now`. -/
abbrev retEvs (at_ : Usize) (row : conn.Conn Bf Rn) (now : U64) (fresh : Bool) :
    List (CallsEv Msg) :=
  (retAll now.val fresh).map (closeEv (slotRecordId at_ row) (endsToPair row.ends))

/-- The selected SYN retry's native clock and saturated count agree with
the current incarnation before processing the due expiry. -/
def SynRetryMatches {cs : Nat → List (Inc Msg)} (at_ : Usize) (row : conn.Conn Bf Rn) : Prop :=
  ∀ inc, (cs (slotRecordId at_ row)).getLast? = some inc →
    let position := UInt32.ofNat row.send.una.val
    let history := entries inc.log
    ordinaryRtoStallSince inc.agreed history position = some row.retrans.retry_since.val ∧
    row.retrans.retransmissions.val =
      min (retransmissionTimeouts inc.agreed history position) U8.max

/-- **The record of a passive SYN-RECEIVED row at its R2 return.** Its last log `inc`, the
LISTEN log it carries back, and the log the return ends (`Inc.Ok`, `ClosedIncOk` after the
tick, `IncFacts`), whichever reports the R1 marks raise. -/
theorem listen_record {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64}
    {ro ao : Bool} {at_ : Usize} {row : conn.Conn Bf Rn} {now : U64}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hold : SlotInv laws config key cs l clk ro ao at_ row)
    (hclk : clk = now)
    (hlat : (tcpHostForm config.receive_bytes key).latest l = now.val)
    (hhost_t : ∀ e ∈ toHostLog l, ∀ ta, e.time = some ta → ta ≤ now.val)
    (hst : row.state = .SynReceived)
    (hop : row.opened = conn.Opened.Passive)
    (hnotw : ¬ (row.reopen.from_tw = true ∧ row.reopen.saved.isSome = true))
    (hmax : row.send.una.val < row.send.max.val)
    (retry : SynRetryMatches (cs := cs) at_ row)
    (hr2 : R2Hit row now)
    (hno : IdleNoClose row now)
    (hrt : row.timers.retransmit.val ≤ now.val ∧
      row.timers.retransmit.val < seq.FAR.val)
    (hsyn_pa : HasFourTuple row.state → row.send.una = row.send.iss →
      ¬ (row.send.window = 0#u64 ∧ row.probe_answered = conn.Answered.Yes)) :
    ∃ pre inc net,
      cs (slotRecordId at_ row) = pre ++ [inc] ∧
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc ∧
      network inc.pair = some net ∧
      EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 tcpEndpointConfig
        inc.agreed (entries inc.log) inc.start.isReopened ∧
      row.reopen.from_tw = false ∧
      inc.start ≠ .reopened ∧
      listens (listenCarried inc.agreed inc.log) = true ∧
      proj (entries (listenCarried inc.agreed inc.log)) = [] ∧
      awaitsAt (slotRecordId at_ row) (toHostLog l) =
        some ⟨boundToAddr row.bound, UInt16.ofNat row.ends.local_port.val, none⟩ ∧
      phase inc.agreed inc.proto ≠ .start ∧
      ∀ fresh,
        (endInc inc (retEntries now.val fresh) now.val).Ok (tcpLocalConfigOf config.receive_bytes)
          key 0 tcpEndpointConfig ∧
        ClosedIncOk config key (l ++ retEvs at_ row now fresh) (slotRecordId at_ row)
          (endInc inc (retEntries now.val fresh) now.val) ∧
        TcpLayerTopTimersTickFrameRe.IncFacts (endInc inc (retEntries now.val fresh) now.val) := by
  set nm := slotRecordId at_ row with hnm_def
  have hft : HasFourTuple row.state := by rw [hst]; trivial
  have hle : row.now.val ≤ now.val := by rw [← hclk]; exact hold.row_now_le
  have a12 := hold.slot_wf.user_timeout_ms_ok
  have a13 := hold.slot_wf.idle_off_iff
  have hF := hold.slot_wf.connected
  obtain ⟨_, _, _, _, _, b6, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, b22, _, _, _, _, _,
    _, b29, inc, hlast, hm, _⟩ := hF hft
  obtain ⟨pre, hcs⟩ := List.getLast?_eq_some_iff.1 hlast
  have hnm : nm ∈ names (toHostLog l) := hm.in_names
  have hmem : inc ∈ cs nm := by rw [hcs]; exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨net, hnet, _, htr0⟩ := (hR.1 nm hnm).2.2.2.2.2.2.2.2 inc hmem
  have htimes := TcpLayerTopRecoverable.entries_time_le_of_hostReads hR hhost_t hnm inc hmem
  have htw : row.reopen.from_tw = false := by
    cases hf : row.reopen.from_tw with
    | false => rfl
    | true =>
      obtain ⟨_, _, saved, _, _, found, _, _⟩ := hold.reopen_saved_sync inc
        ⟨(by rw [hst]; exact fun h0 => by cases h0), hlast, hm⟩ hf
      exact absurd ⟨hf, by rw [found]; rfl⟩ hnotw
  have hlc := hm.syn_recv_listen_carried hst hop htw
  dsimp only at hlc
  obtain ⟨hnreop, hlistens, _, hprojlc, haw_l, _, _⟩ := hlc
  have huna_iss : row.send.una = row.send.iss := (hold.syn_una_iss_sync hft).1 (Or.inr hst)
  have hph : phase inc.agreed inc.proto ≠ .start := by
    rw [hm.phase_eq]; simp [rowPhase, hst]
  have hntw : row.state ≠ conn.State.TimeWait := by rw [hst]; exact fun h0 => by cases h0
  have o1 := TcpLayerTopTimersTickReturnRfc.no_pa_of_syn_pa hm hft hntw hsyn_pa
  have o4 := TcpLayerTopTimersTickReturnRfc.ece_ok_of_retransmit_due now hm hft hntw hrt
  have hlimit := hold.retrans_limits_wf
  obtain ⟨logicalClock, preCount⟩ := retry inc hlast
  have hiss : row.send.iss.val ≤ row.send.una.val := Nat.le_of_eq (congrArg UScalar.val huna_iss.symm)
  have owns := TcpLayerTopTimersTickRow.earliestOutstanding_of_row hm hft hiss (Nat.le_of_lt hmax) (span_of_room b6)
  rw [ite_eq_left hmax] at owns
  have oldest : earliestRtoPosition inc.agreed (entries inc.log) = some (UInt32.ofNat row.send.una.val) := by
    change earliestOutstanding inc.agreed (proj (entries inc.log)) = _ at owns
    simp [earliestRtoPosition, owns]
  have finite : row.retrans.retry_since.val < seq.FAR.val := by
    simpa only [huna_iss, decide_true, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] using hr2.1
  have count := TcpLayerTopTimersRtoRfc.syn_r2_count_at_selected_expiry
    row inc.agreed (entries inc.log) now.val huna_iss
    ((TcpLayerTopTimersTickReturnRfc.synAcked_iff hm hst huna_iss hmax).mpr huna_iss)
    finite oldest logicalClock preCount hr2.2.1
  have hut_false := TcpLayerTopTimersTickReturnRfc.hut_false_of_idleNoClose now hm hst huna_iss
    (Nat.le_of_lt hmax) (span_of_room b6) a12 a13 (fun hon => (hold.idle_deadlines_exact.2.2.2.1 hon).2) hno
  refine ⟨pre, inc, net, hcs, hm, hnet, htr0, htw, hnreop, hlistens, hprojlc, haw_l, hph,
    fun fresh => ?_⟩
  obtain ⟨htr', hno', hret', hact'⟩ := TcpLayerTopTimersTickReturnRfc.return_entries_rfc now fresh
    hm hst ((hm.syn_recv_passive hst).2 (Or.inl hop)) huna_iss hmax (span_of_room b6)
    hlimit o1 hut_false o4 logicalClock count hr2 htr0 htimes
  exact TcpLayerTopTimersTickReturnEnded.ended_record (config := config)
    (p := endsToPair row.ends) hR hnm hcs (hRows.reopen_no_syn_data _ hnm)
    (hRows.listen_start_clean _ hnm) (hRows.all_syns_ws _ hnm inc hmem) hm.not_ended hlat hhost_t
    (retAll_close now.val fresh) (proj_retEntries now.val fresh) hnet htr' hno' hret' hact'
    (fun _ => TcpLayerTopTimersTickReturnListenLog.startClean_endInc inc now.val fresh hph hprojlc)

/-- **An R2 return to LISTEN that `settle_listen` keeps.** -/
theorem return_listen_keep_step_onTime {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row rowI : conn.Conn Bf Rn} {now : U64}
    {back : Option (conn.Conn Bf Rn) → Rw} {rs : conn.ReopenState} {cm : U8}
    (hRel : TcpTopRel mem laws config key s l h)
    {cs : Nat → List (Inc Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l)
    (hdueBefore : DueInv mem laws s cs l)
    (hnow : s.clock = now)
    (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back))
    (hst : row.state = .SynReceived)
    (hop : row.opened = conn.Opened.Passive)
    (hnotw : ¬ (row.reopen.from_tw = true ∧ row.reopen.saved.isSome = true))
    (hmax : row.send.una.val < row.send.max.val)
    (retry : SynRetryMatches (cs := cs) at_ row)
    (hr2 : R2Hit row now)
    (hno : IdleNoClose row now)
    (hk : IdleKept ({ ({ row with now := now } : conn.Conn Bf Rn) with owes := true }) rowI now)
    (hrs : rs.from_tw = false ∧ rs.saved = none)
    (hcold : ColdMaskSound (listenOf rowI rs cm))
    (hlisten : ∀ j r2, j ≠ at_ → SlotSome mem s j r2 →
      r2.state = .Listen → row.ends.local_port = r2.ends.local_port →
      bounds_overlap row.bound r2.bound = ok false ∧ bounds_overlap r2.bound row.bound = ok false)
    (hrt : row.timers.retransmit.val ≤ now.val ∧
      row.timers.retransmit.val < seq.FAR.val)
    (hsyn_pa : HasFourTuple row.state → row.send.una = row.send.iss →
      ¬ (row.send.window = 0#u64 ∧ row.probe_answered = conn.Answered.Yes)) :
    (TcpTopRel mem laws config key
        (raiseFlags (listenOf rowI rs cm) { s with rows := back (some (listenOf rowI rs cm)) })
        (l ++ retEvs at_ row now (r1Fresh rowI)) h ∧
      (tcpHostForm config.receive_bytes key).At now.val (retEvs at_ row now (r1Fresh rowI)) ∧
      (∀ e ∈ retEvs at_ row now (r1Fresh rowI), (tcpHostForm config.receive_bytes key).Own e) ∧
      ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ retEvs at_ row now (r1Fresh rowI))) cs' ∧
      RowsInv mem laws config key (raiseFlags (listenOf rowI rs cm) { s with rows := back (some (listenOf rowI rs cm)) }) cs' (l ++ retEvs at_ row now (r1Fresh rowI)) ∧
      NotBeforeInv mem laws (raiseFlags (listenOf rowI rs cm) { s with rows := back (some (listenOf rowI rs cm)) }) cs' (l ++ retEvs at_ row now (r1Fresh rowI)) ∧
      DueInv mem laws (raiseFlags (listenOf rowI rs cm) { s with rows := back (some (listenOf rowI rs cm)) }) cs' (l ++ retEvs at_ row now (r1Fresh rowI)) ∧
      ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) ∧
      OnTime (tcpHostForm config.receive_bytes key) l (retEvs at_ row now (r1Fresh rowI)) now.val now.val := by
  obtain ⟨kao, kaf, ka, ut, it, wt, rfl⟩ := idleKept_eq hk
  set nm := slotRecordId at_ row with hnm_def
  set p := endsToPair row.ends with hp_def
  set t := now.val with ht_def
  set rI : conn.Conn Bf Rn := { ({ ({ row with now := now } : conn.Conn Bf Rn) with owes := true } :
      conn.Conn Bf Rn) with
    incarnation.keep_alive_owed := kao, incarnation.keep_alive_from := kaf,
    incarnation.timers := { ({ ({ row with now := now } : conn.Conn Bf Rn) with owes := true } :
      conn.Conn Bf Rn).timers with idle := it, wake := wt },
    incarnation.keep_alive_at := ka, incarnation.user_timeout_at := ut } with hrI_def
  set fresh := r1Fresh rI with hfresh_def
  have hft : HasFourTuple row.state := by rw [hst]; trivial
  have hci := hRel.clock_inv
  have hlat : (tcpHostForm config.receive_bytes key).latest l = t := by rw [← hci.clock_eq, hnow]
  have hhost_t : ∀ e ∈ toHostLog l, ∀ ta, e.time = some ta → ta ≤ t := by
    rw [ht_def, ← hnow]; exact hci.host_time_le
  have hle : row.now.val ≤ now.val := by rw [← hnow]; exact hci.row_now_le at_ row hslot
  have hup := slotUpdate_raise (laws := laws) (row1 := listenOf rI rs cm) hmut
  have hE := retAll_close t fresh
  obtain ⟨hhost, hxopen, hxtime, hsilent, htime, howed⟩ :=
    closeEvs_frame (nm := nm) (p := p) hE
  -- the queued reports
  obtain ⟨prs0, _, _, hp2, _⟩ := hRel.host_queue.pending_reports_match
  have hrpr := TcpLayerTopTimersTickReturnEvents.rowPendingReports_r1
    (A := rI) (B := listenOf rI rs cm) rfl
  have hpend := TcpLayerTopTimersTickReturnEvents.pending_r1 (A := rI) (B := listenOf rI rs cm) rfl
    (hp2 at_ row hslot)
  have hold := slotInv_of_invs hRel.clock_inv hRel.host_queue hRows hnb hdueBefore hslot
  obtain ⟨pre, inc, net, hcs, hm, hnet, htr0, htw, hnreop, hlistens, hprojlc, haw_l, hph, hend⟩ :=
    listen_record hR hRows hold hnow hlat hhost_t hst hop hnotw hmax retry hr2 hno hrt hsyn_pa
  obtain ⟨hokE, hclE, hfE⟩ := hend fresh
  have hnm : nm ∈ names (toHostLog l) := hm.in_names
  have hF := hold.slot_wf.connected
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, b21, _⟩ := hF hft
  -- the LISTEN log
  have hv0 := TcpLayerTopHandshakeSynRecvToListen.validTraceUntimed_nil _ _ _ _ _ htr0.2.2.2.2.1
  have hloc := TcpLayerTopHandshakeSynRecvBoundLocal.bound_local hm hst hop htw net (entries inc.log)
    (List.Sublist.refl _) (TcpLayerTopHandshakeSynRecvBoundLocal.openOk_of_trace htr0)
  have hokN := TcpLayerTopTimersTickReturnListenLog.incOk_listenAfter
    (tcpLocalConfigOf config.receive_bytes) key net hm hst hop htw hnet rfl hv0 hloc
  have hfN := TcpLayerTopTimersTickReturnListenLog.incFacts_listenAfter hm hst hop htw
  have hprotoN : (listenAfter inc).proto = [] := by
    show proj (entries (listenCarried inc.agreed inc.log ++ [])) = []
    rw [List.append_nil]; exact hprojlc
  have hre0 : IncReopens (tcpLocalConfigOf config.receive_bytes) key 0 (pre ++ [inc]) := by
    have h0 := (hR.1 nm hnm).2.2.2.1
    rw [hcs] at h0; exact h0
  have hre := TcpLayerTopHandshakeSynRecvEndNextListenSlot.incReopens_end_next inc
    (endInc inc (retEntries t fresh) t) (listenAfter inc) pre hre0 (hm.syn_recv_not_resumed hst)
    rfl (by simp [listenAfter]) (fun _ _ h0 => absurd h0 hnreop)
  -- no other record listens on an overlapping bound
  have notBlocked := TcpLayerTopHandshakeSynRecvListenRules.not_blocked_of_rows hR hRows hslot hst
    hlisten haw_l
  have htcb : ∀ q, q ∈ (stateOf (pre ++ [endInc inc (retEntries t fresh) t, listenAfter inc])
      (TcpLayerTopRecoverable.total pre + inc.own.length + (retEntries t fresh).length + 1)
      (awaitsAt nm (toHostLog l))).tcbs →
      q ∈ (stateOf (pre ++ [inc]) (TcpLayerTopRecoverable.total pre + inc.own.length)
        (awaitsAt nm (toHostLog l))).tcbs := by
    intro q hq
    exfalso
    unfold stateOf at hq
    rw [TcpLayerTopTimersTickReturnReads.current_endInc_new] at hq
    dsimp only at hq
    have hp0 : proj (entries (listenAfter inc).carried) = [] := hprojlc
    have hl0 : listens (listenAfter inc).carried = true := hlistens
    have he0 : ended ([] : List Event) = false := rfl
    have hph0 : phase (listenAfter inc).agreed [] = .start := rfl
    rw [hp0, he0, hph0, hl0] at hq
    cases haw0 : awaitsAt nm (toHostLog l) <;> simp [haw0] at hq
  have hR' := TcpLayerTopTimersTickReturnReads.hostReads_append_reincarnate
    (c_new := listenAfter inc) hR hnm hcs
    (hm.pair_eq hft) (retEntries t fresh) hhost_t (retEntries_time t fresh)
    (retEntries_quiet t fresh) rfl rfl (by rw [hprotoN]; rfl)
    (TcpLayerTopTimersTickReturnListenLog.follows_listenAfter _ inc t fresh hnreop hph)
    (by simp [listenAfter]) (fun _ aw haw hb => notBlocked ⟨aw, haw, hb⟩)
    (fun w hw hb => notBlocked ⟨w, TcpLayerTopTimersTickShared.stateOf_listening_eq hw, hb⟩) htcb
    hokE hokN hre
  -- the LISTEN row matches the LISTEN log
  have hmI := TcpLayerTopTimersTickCalmIdle.rmi_idle_kept
    (TcpLayerTopTimersTickRfc.rmi_owes_true (TcpLayerTopTimersTickRfc.rmi_now_bump hm hle))
    (Nat.le_refl _) (fun _ => Nat.le_trans b21 hle) hk
  have hnames' : nm ∈ names (toHostLog (l ++ retEvs at_ row now fresh)) := by
    rw [toHostLog_append, hhost, TcpLayerTopRecoverable.names_append]
    exact List.mem_append_left _ hnm
  have hawait' : awaitsAt nm (toHostLog (l ++ retEvs at_ row now fresh)) =
      some ⟨boundToAddr row.bound, UInt16.ofNat row.ends.local_port.val, none⟩ := by
    rw [toHostLog_append, hhost, awaitsAt_append_conns nm nm _ _ hxopen]
    exact haw_l
  have hmR := TcpLayerTopTimersTickReturnListenLog.listenRow_r1_match hmI hst hop htw rs cm
    hnames' hawait' (tcpLocalConfigOf config.receive_bytes) key net rfl hv0 hloc
  have hlastN : (csEnd cs nm pre (endInc inc (retEntries t fresh) t) [listenAfter inc] nm).getLast? =
      some (listenAfter inc) := by
    simp [csEnd]
  let endedRecord := endInc inc (retEntries t fresh) t
  let records := csEnd cs nm pre endedRecord [listenAfter inc]
  let suffix := retEvs at_ row now fresh
  have framed := (TcpLayerTopTimersTickFrameRe.rel_of_slot_reincarnate_with_records
      (cs' := records) (ie := endedRecord) (cn := listenAfter inc)
      (hdtw := fun _ _ hb => absurd (TcpLayerTopHandshakeSynRecvEndNextListenSlot.listenRow_deferred _ rs) hb) hRel hR hRows hnb hdueBefore hslot hup raiseFlags_ro
    raiseFlags_ao rfl rfl rfl rfl hst (Or.inl rfl) (fun _ => hlisten)
    (fun _ hb => absurd (TcpLayerTopHandshakeSynRecvEndNextListenSlot.listenRow_deferred _ rs) hb)
    hhost (TcpLayerTopTimersTickCloseLog.closeEvs_no_wire_close_of_close
      (TcpLayerTopTimersTickReturnEnded.retAll_close now.val fresh)) (TcpLayerTopTimersTickCloseLog.closeEvs_no_rtt_cleared_of_close
      (TcpLayerTopTimersTickReturnEnded.retAll_close now.val fresh))
    hxopen (by rw [hnow]; exact hxtime) hsilent (by rw [hnow]; exact htime) howed
    (TcpLayerTopTimersTickReturnEvents.retEvs_prs hrpr) hpend (by
    refine ⟨?_, fun n hn => by
      change (if n = nm then _ else cs n) = cs n
      exact ite_eq_right hn, ?_,
      hfE, hfN, ?_, hclE, fun _ => hmR, fun h0 => by cases h0⟩
    · rw [toHostLog_append, hhost]; exact hR'
    · intro c hc
      have hc' : c ∈ pre ++ [endInc inc (retEntries t fresh) t, listenAfter inc] := by
        simpa [records, endedRecord, csEnd, hnm_def] using hc
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc'
      rcases hc' with hc | rfl | rfl
      · left; rw [hcs, List.dropLast_concat]; exact hc
      · right; left; rfl
      · right; right; rfl
    · exact TcpLayerTopTimersTickReturnListenSlot.slotInv_listenRow
        (X := { (clearLimitedTransmit rI) with
          incarnation.retrans := { rI.retrans with
            retransmissions := rtoExpiryCount rI, r1_advised := true, negative_advice_owed := true },
          reports := r1Reports rI, incarnation.cold_mask := cm }) hold hst hrs rfl rfl
        (TcpLayerTopTimersTickReturnRows.r1Reports_close _) rfl rfl rfl rfl rfl rfl
        rfl rfl rfl rfl rfl rfl (by show now.val ≤ s.clock.val; rw [hnow])
        (fun h0 => by simp only [raiseFlags, Bool.or_eq_false_iff] at h0; exact h0.1)
        (fun h0 => by simp [raiseFlags, listenOf, listenRow] at h0) hcold
        hlastN hmR
    ))
  have postReads := framed.2.1
  have postRows := framed.2.2.1
  have otherRecords := framed.2.2.2.2.2
  have namesKept : ∀ n, n ∈ names (toHostLog (l ++ suffix)) → n ∈ names (toHostLog l) := by
    intro n named
    rw [toHostLog_append, hhost, TcpLayerTopRecoverable.names_append, List.mem_append] at named
    rcases named with old | added
    · exact old
    · obtain rfl := TcpLayerTopTimersTickFrameLog.names_conns added
      exact hm.in_names
  have temporal : OnTime (tcpHostForm config.receive_bytes key) l suffix t t := by
    intro recoverable
    have clockBound : s.clock.val ≤ t := by rw [hnow]
    obtain ⟨oldDeadlines, _, oldFresh⟩ :=
      TcpLayerTopRecoverable.ackDeadlines_and_live_of_rel_recoverable
        hRel.clock_inv hR hRows clockBound recoverable
    have oldMember : inc ∈ cs nm := by rw [hcs]; simp
    have oldActive : ActiveRowInc mem laws s cs l at_ row inc := by
      refine ⟨hslot, ?_, ?_, hm⟩
      · rw [hst]; intro impossible; cases impossible
      · rw [hcs]; simp
    have endProto : endedRecord.proto = inc.proto ++ [.closed t .toListenTimeout] :=
      TcpLayerTopTimersTickReturnEnded.proto_endInc inc t (proj_retEntries t fresh)
    have timedEnded : AckDeadlinesOkCalls (l ++ suffix) nm endedRecord.agreed endedRecord.proto ∧
        FinishedAckOkCalls (l ++ suffix) nm endedRecord.agreed endedRecord.proto := by
      change AckDeadlinesOkCalls (l ++ suffix) nm inc.agreed endedRecord.proto ∧
        FinishedAckOkCalls (l ++ suffix) nm inc.agreed endedRecord.proto
      rw [endProto]
      apply TcpLayerTopCloseHelpers.ack_and_fin_snoc_close_at_t
        (oldDeadlines nm hm.in_names inc oldMember) (oldFresh at_ row inc oldActive)
      · intro e member rx eq
        obtain rfl := List.mem_singleton.mp member
        cases eq
      · intro e member
        obtain rfl := List.mem_singleton.mp member
        rfl
      · simp
      · rw [← endProto]; exact hclE.1
    have emptyTimed : AckDeadlinesOkCalls (l ++ suffix) nm (listenAfter inc).agreed (listenAfter inc).proto ∧
        FinishedAckOkCalls (l ++ suffix) nm (listenAfter inc).agreed (listenAfter inc).proto := by
      rw [hprotoN]
      exact ⟨fun _ _ _ _ read => by simp at read, fun _ _ read => by simp at read⟩
    refine TcpLayerTopDataRelOnTime.recoverable_of_tcpTopInv_step recoverable
      hRel.clock_inv hR hRows framed.1.clock_inv framed.1.host_queue postReads postRows
      (fun e member => List.mem_append_left _ member) hlat.le ?_ ?_ ?_
      framed.1.kept.allowed.2.2.2.2.1
    · rw [← framed.1.clock_inv.clock_eq]
      exact clockBound
    · intro j actual current active
      rcases (slot_cases hup hslot j actual).mp active.1 with ⟨rfl, rfl⟩ | ⟨other, _⟩
      · right
        have empty := (active.2.2.2.listen_sync rfl).2.2.1
        rw [empty]
        exact ⟨fun _ _ _ _ read => by simp at read, fun _ _ read => by simp at read⟩
      · left
        have different : slotRecordId j actual ≠ nm :=
          fun same => other (TcpLayerTopTimersTickFrameLog.slotRecordId_eq_iff same)
        exact ⟨otherRecords _ different, namesKept _ active.2.2.2.in_names⟩
    · intro n named current member notOwned
      have ended := (postRows.closed_inc_ended n named current member notOwned).1
      have oldNotOwned : ¬ ActiveRowOwns mem laws s l n current := by
        rintro ⟨j, actual, _, _, _, matched⟩
        rw [matched.not_ended] at ended
        cases ended
      by_cases same : n = nm
      · subst n
        have casesCurrent : current ∈ pre ++ [endedRecord, listenAfter inc] := by
          simpa only [records, csEnd, ↓reduceIte] using member
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at casesCurrent
        rcases casesCurrent with old | rfl | rfl
        · left
          refine ⟨hm.in_names, ?_, oldNotOwned⟩
          rw [hcs]; exact List.mem_append_left _ old
        · exact Or.inr timedEnded
        · exact Or.inr emptyTimed
      · left
        refine ⟨namesKept n named, ?_, oldNotOwned⟩
        rw [← otherRecords n same]
        exact member
  exact ⟨⟨framed.1, TcpLayerTopTimersTickShared.at_of_time_list _ htime,
    (fun e he => ⟨(hsilent e he).1, (hsilent e he).2.1⟩), records, framed.2⟩, temporal⟩


theorem return_listen_keep_step {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row rowI : conn.Conn Bf Rn} {now : U64}
    {back : Option (conn.Conn Bf Rn) → Rw} {rs : conn.ReopenState} {cm : U8}
    (hRel : TcpTopRel mem laws config key s l h)
    {cs : Nat → List (Inc Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l)
    (hdueBefore : DueInv mem laws s cs l)
    (hnow : s.clock = now)
    (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back))
    (hst : row.state = .SynReceived)
    (hop : row.opened = conn.Opened.Passive)
    (hnotw : ¬ (row.reopen.from_tw = true ∧ row.reopen.saved.isSome = true))
    (hmax : row.send.una.val < row.send.max.val)
    (retry : SynRetryMatches (cs := cs) at_ row)
    (hr2 : R2Hit row now)
    (hno : IdleNoClose row now)
    (hk : IdleKept ({ ({ row with now := now } : conn.Conn Bf Rn) with owes := true }) rowI now)
    (hrs : rs.from_tw = false ∧ rs.saved = none)
    (hcold : ColdMaskSound (listenOf rowI rs cm))
    (hlisten : ∀ j r2, j ≠ at_ → SlotSome mem s j r2 →
      r2.state = .Listen → row.ends.local_port = r2.ends.local_port →
      bounds_overlap row.bound r2.bound = ok false ∧ bounds_overlap r2.bound row.bound = ok false)
    (hrt : row.timers.retransmit.val ≤ now.val ∧
      row.timers.retransmit.val < seq.FAR.val)
    (hsyn_pa : HasFourTuple row.state → row.send.una = row.send.iss →
      ¬ (row.send.window = 0#u64 ∧ row.probe_answered = conn.Answered.Yes)) :
    TcpTopRel mem laws config key
        (raiseFlags (listenOf rowI rs cm) { s with rows := back (some (listenOf rowI rs cm)) })
        (l ++ retEvs at_ row now (r1Fresh rowI)) h ∧
      (tcpHostForm config.receive_bytes key).At now.val (retEvs at_ row now (r1Fresh rowI)) ∧
      (∀ e ∈ retEvs at_ row now (r1Fresh rowI), (tcpHostForm config.receive_bytes key).Own e) ∧
      ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ retEvs at_ row now (r1Fresh rowI))) cs' ∧
      RowsInv mem laws config key (raiseFlags (listenOf rowI rs cm) { s with rows := back (some (listenOf rowI rs cm)) }) cs' (l ++ retEvs at_ row now (r1Fresh rowI)) ∧
      NotBeforeInv mem laws (raiseFlags (listenOf rowI rs cm) { s with rows := back (some (listenOf rowI rs cm)) }) cs' (l ++ retEvs at_ row now (r1Fresh rowI)) ∧
      DueInv mem laws (raiseFlags (listenOf rowI rs cm) { s with rows := back (some (listenOf rowI rs cm)) }) cs' (l ++ retEvs at_ row now (r1Fresh rowI)) ∧
      ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n  := by
  exact (return_listen_keep_step_onTime hRel hR hRows hnb hdueBefore hnow hslot hmut hst hop
    hnotw hmax retry hr2 hno hk hrs hcold hlisten hrt hsyn_pa).1

#print axioms return_listen_keep_step_onTime

#print axioms return_listen_keep_step

end

end TcpLayerTopTimersTickReturnListenStep
