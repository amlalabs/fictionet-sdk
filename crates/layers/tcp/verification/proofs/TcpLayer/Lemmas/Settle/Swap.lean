import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Frame.Host.Due
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.ClockFrame
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Recoverable.ClosedAck
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Settle.Rehoused
import TcpLayer.Lemmas.Settle.Resized
import TcpLayer.Lemmas.Start.ResetClosedInPlaceSpec
import TcpLayer.Top.Join.RowsKept
import TcpLayer.Inv.TopInv.RowsInvKeep
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Effect.Conn.ChallengeLimitDefault
import TcpLayer.Effect.Conn.IcmpReportNone
import TcpLayer.Effect.Conn.ReportsEmpty
import TcpLayer.Effect.Conn.RetransLimitsDefault
import TcpLayer.Effect.Conn.SettingsDefault
import TcpLayer.Effect.Conn.TimersNone
import TcpLayer.Lemmas.Cookie.Tag

/-! # A clean CLOSED row changes for a fresh one, and a row in TIME-WAIT gets other memory

`swap_keeps`: `TcpTopInvPlus` holds after a step that changes only the host's
rows and its prepared choice, when the new table is no shorter, every row the new table holds is the row
the old table held in the same place, on other memory when it rests (`Rehoused`), or a fresh CLOSED row
(`TcpLayerTopStart.InitialRowFacts`), and every row the old table held is
still there or was a CLOSED row that owes no reset and has no report pending
(`ClosedClean`). The log, what crossed, the names and the host's generation are
unchanged. No clause of the invariant reads `prepared`. The connections that have no name yet may get memory of other
sizes (`config'`).

The RFC reading does not tell an empty place from a CLOSED row: every clause
about a connection's log reads only rows that are not CLOSED
(`ActiveRowInc`, `ActiveRowOwns`), so putting a fresh row where a clean
CLOSED one was changes none of them.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus TcpLayerTopStart

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerSettle

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config config' : TcpHostConfig} {key : Std.Array U8 32#usize}

/-- A CLOSED row that owes no reset and has no report pending. -/
structure ClosedClean {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop where
  closed : row.state = .Closed
  reset : row.reset = .None
  pending : row.reports.pending = false

/-- A fresh row has no report to give. -/
theorem _root_.TcpLayerTopStart.InitialRowFacts.no_reports {config : RowPlaces} {row : conn.Conn Bf Rn}
    (f : InitialRowFacts laws config row) : rowPendingReports row = [] := by
  simp [rowPendingReports, f.reports, conn.Reports.EMPTY_eq, conn.IcmpReport.NONE_eq]

/-- What a closed record of the log owes stays so when connections that have no name get other memory. -/
private theorem closedInc_resized {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)} {nm : Nat} {inc : Inc Msg}
    {s : Tcp M Bf Rn Rw Ow} (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (clock : ClockInv mem laws config' key cookieKey deviceMtu s l)
    (reads : HostReads (tcpNamedConfigOf config'.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs
      (tcpCookieTags cookieKey))
    (named : nm ∈ names (toHostLog l)) (member : inc ∈ cs nm)
    (closed : TcpLayerTopTimersTickLogParts.ClosedIncOk config key cookieKey deviceMtu l nm inc) :
    TcpLayerTopTimersTickLogParts.ClosedIncOk config' key cookieKey deviceMtu l nm inc :=
  ⟨closed.1, closed.2.1, fun rec => TcpLayerTopRecoverable.closed_ack_of_recoverable reads
    (rows.reopen_no_syn_data nm named) (rows.listen_start_clean nm named) (rows.all_syns_ws nm named inc member)
    (fun e among ta timed => clock.clock_eq ▸ clock.host_time_le e among ta timed) rec named member closed.1⟩

theorem swap_keeps {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (t : Rw) (p : Prepared)
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (size : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t = ok n ∧
      config'.connections.val ≤ n.val ∧ NoMemoryPast config' n)
    (more : ∀ n n', mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t = ok n' → n.val ≤ n'.val)
    (added : ∀ j r, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t j = ok (some r) →
      (∃ old, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j = ok (some old) ∧ Rehoused laws old r ∧
          config'.places (slotRecordId j r) = config.places (slotRecordId j r)) ∨
        InitialRowFacts laws (config'.places (slotRecordId j r)) r)
    (removed : ∀ j r, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j = ok (some r) →
      (∃ next, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t j = ok (some next) ∧ Rehoused laws r next) ∨
        ClosedClean r)
    (ungiven : UngivenPlaces laws config' { s with rows := t, prepared := p })
    (limits : config'.toConfig = config.toConfig)
    (sizes : SameFor (names (toHostLog l)) (tcpNamedConfigOf config.receive_bytes deviceMtu)
      (tcpNamedConfigOf config'.receive_bytes deviceMtu)) :
    TcpTopInvPlus mem laws config' key cookieKey deviceMtu { s with rows := t, prepared := p } l h := by
  let s' : Tcp M Bf Rn Rw Ow := { s with rows := t, prepared := p }
  have hq := H.host_queue
  obtain ⟨cs, hR, ⟨hRows, hRec⟩, hNB, hDue⟩ := H.witness
  obtain ⟨n, counted, -⟩ := hRows.count_ok
  obtain ⟨n', counted', -⟩ := id size
  have back : ∀ j r, SlotSome mem s' j r → (∃ old, SlotSome mem s j old ∧ Rehoused laws old r ∧
      config'.places (slotRecordId j r) = config.places (slotRecordId j r)) ∨
        InitialRowFacts laws (config'.places (slotRecordId j r)) r := by
    rintro j r ⟨_, -, -, hr⟩
    exact (added j r hr).imp_left fun ⟨old, held, moved, same⟩ =>
      ⟨old, TcpLayerTopJoin.slotSome_of_read laws ⟨n, counted⟩ held, moved, same⟩
  have fwd : ∀ j r, SlotSome mem s j r → (∃ next, SlotSome mem s' j next ∧ Rehoused laws r next) ∨ ClosedClean r := by
    rintro j r ⟨m, hm, hlt, hr⟩
    exact (removed j r hr).imp_left fun ⟨next, held, moved⟩ =>
      ⟨next, ⟨n', counted', hlt.trans_le (more m n' hm counted'), held⟩, moved⟩
  have active_back : ∀ j r c, ActiveRowInc deviceMtu mem laws s' cs l j r c →
      ∃ old, ActiveRowInc deviceMtu mem laws s cs l j old c ∧ Rehoused laws old r := by
    rintro j r c ⟨hs, hne, hlast, hm⟩
    rcases back j r hs with ⟨_, hs0, moved, -⟩ | hf
    · refine ⟨_, ?_, moved⟩
      obtain ⟨c0, active, -⟩ := active_of_open hRows hs0 (by cases moved <;> exact hne)
      cases moved <;> (cases active.2.2.1.symm.trans hlast; exact active)
    · exact absurd hf.state hne
  have owns_back : ∀ nm, ∀ c ∈ cs nm, ActiveRowOwns deviceMtu mem laws s l nm c → ActiveRowOwns deviceMtu mem laws s' l nm c := by
    rintro nm c member ⟨j, r, hs, hne, hid, hm⟩
    rcases fwd j r hs with ⟨next, hs1, moved⟩ | hc
    · refine ⟨j, next, hs1, ?_⟩
      cases moved with
      | same => exact ⟨hne, hid, hm⟩
      | moved rests _ => exact ⟨hne, hid, (Waits.of_rests hR hRows hNB hs rests member hm).matches hm⟩
    · exact absurd hc.closed hne
  have hClk : ClockInv mem laws config' key cookieKey deviceMtu s l := H.clock_inv.resized limits
  have hR' := sizes.reads hR
  refine ⟨kept_resized sizes H.kept, ?_, ?_, ⟨cs, hR', ⟨?_, ?_⟩, ?_, ?_⟩, H.only_logged, H.opened⟩
  · -- ClockInv: only the rows and their count change.
    refine hClk.frame [.rows, .count] ?_ ?_
    · clock_same
    · clock_rest
      case turn_bound =>
        exact fun m hm => (hClk.turn_bound n counted).imp_right (·.trans_le (more n m counted hm))
      case row_now_le =>
        intro i r hs
        rcases back i r hs with ⟨_, hs0, moved, -⟩ | hf
        · cases moved <;> exact (hClk.row_now_le i _ hs0 :)
        · simp [hf.now]
      case row_ecn_hold_clock =>
        intro i r hs
        rcases back i r hs with ⟨_, hs0, moved, -⟩ | hf
        · cases moved <;> exact (hClk.row_ecn_hold_clock i _ hs0 :)
        · intro four
          rw [hf.state] at four
          exact False.elim four
      case row_fresh_isn =>
        intro i r hs
        rcases back i r hs with ⟨_, hs0, moved, -⟩ | hf
        · cases moved <;> exact (hClk.row_fresh_isn i _ hs0 :)
        · exact FreshIsnClock.of_closed hf.state
  · -- HostQueueInv
    obtain ⟨ost, host, hlen, hring, hnd, haborts, hrows⟩ := hq.owed_match
    obtain ⟨prs, hprs, hprs_nd, hprs_iff, hprs_mem⟩ := hq.pending_reports_match
    exact
      { owed_match := ⟨ost, host, hlen, hring, hnd,
          (fun nm entry hin => by
            obtain ⟨i, r, ends, sq, tos, hop, tp, tv, te, hs, hid, hrst, hm⟩ := haborts nm entry hin
            rcases fwd i r hs with ⟨next, hs1, moved⟩ | hc
            · cases moved <;> exact ⟨i, _, ends, sq, tos, hop, tp, tv, te, hs1, hid, hrst, hm⟩
            · rw [hc.reset] at hrst; cases hrst),
          fun i r ends sq tos hop tp tv te hs hrst => by
            rcases back i r hs with ⟨_, hs0, moved, -⟩ | hf
            · cases moved <;> exact (hrows i _ ends sq tos hop tp tv te hs0 hrst :)
            · rw [hf.reset] at hrst; cases hrst⟩
        deferred_rows_sync := fun ⟨i, r, hs, hne, hbit⟩ => by
          rcases back i r hs with ⟨_, hs0, moved, -⟩ | hf
          · cases moved <;> exact hq.deferred_rows_sync ⟨i, _, hs0, hne, hbit⟩
          · exact absurd hf.state hne
        deferred_row_logged := fun i r hs hne hbit => by
          rcases back i r hs with ⟨_, hs0, moved, -⟩ | hf
          · cases moved <;> exact (hq.deferred_row_logged i _ hs0 hne hbit :)
          · exact absurd hf.state hne
        deferred_timers := fun i r hs hne hbit => by
          rcases back i r hs with ⟨_, hs0, moved, -⟩ | hf
          · have past := hq.deferred_timers i _ hs0
            cases moved with
            | same => exact past hne hbit
            | moved => exact { past hne hbit with }
          · exact absurd hf.state hne
        deferred_owed_imp := hq.deferred_owed_imp
        deferred_mask_bits := hq.deferred_mask_bits
        deferred_at_far := hq.deferred_at_far
        reports_owed_sound := fun h0 i r hs => by
          rcases back i r hs with ⟨_, hs0, moved, -⟩ | hf
          · cases moved <;> exact (hq.reports_owed_sound h0 i _ hs0 :)
          · rw [hf.reports]; simp [conn.Reports.EMPTY_eq]
        advice_owed_sound := fun h0 i r hs => by
          rcases back i r hs with ⟨_, hs0, moved, -⟩ | hf
          · cases moved <;> exact (hq.advice_owed_sound h0 i _ hs0 :)
          · rw [hf.retrans]; simp [conn.RetransLimits.DEFAULT_eq]
        pending_reports_match := ⟨prs, hprs, hprs_nd,
          fun i r hs => by
            rcases back i r hs with ⟨_, hs0, moved, -⟩ | hf
            · cases moved <;> exact (hprs_iff i _ hs0 :)
            · rw [hf.no_reports, hf.reports]; simp [conn.Reports.EMPTY_eq],
          fun nm rp => by
            rw [hprs_mem nm rp]
            constructor
            · rintro ⟨i, r, hs, hid, hr⟩
              rcases fwd i r hs with ⟨next, hs1, moved⟩ | hc
              · cases moved <;> exact ⟨i, _, hs1, hid, hr⟩
              · have hnone : rowPendingReports r = [] := by
                  by_contra hne
                  have := (hprs_iff i r hs).mpr hne
                  rw [hc.pending] at this; cases this
                rw [hnone] at hr; cases hr
            · rintro ⟨i, r, hs, hid, hr⟩
              rcases back i r hs with ⟨_, hs0, moved, -⟩ | hf
              · cases moved <;> exact ⟨i, _, hs0, hid, hr⟩
              · rw [hf.no_reports] at hr; cases hr⟩ }
  · -- RowsInv
    exact
      (hRows.keep_same_history
        (activeBack := fun i r c ha => by
          obtain ⟨old, was, moved⟩ := active_back i r c ha
          exact ⟨old, was, by cases moved <;> exact ⟨rfl, rfl⟩⟩)
      { count_ok := size
        rows := fun i r hs => by
          rcases back i r hs with ⟨old, hs0, moved, same⟩ | hf
          · rw [same]
            cases moved with
            | same => exact hRows.rows i r hs0
            | moved rests _ => exact rehoused_clauses (hRows.rows i _ hs0)
          · exact hf.rowClauses
        reopen_no_syn_data := hRows.reopen_no_syn_data
        listen_start_clean := hRows.listen_start_clean
        all_syns_ws := hRows.all_syns_ws
        slot_wf := fun i r hs => by
          rcases back i r hs with ⟨old, hs0, moved, same⟩ | facts
          · rw [same]
            cases moved with
            | same => exact hRows.slot_wf i r hs0
            | moved rests fits =>
              have wf := hRows.slot_wf i _ hs0
              obtain ⟨c, active, -⟩ := active_of_open hRows hs0 (by rw [show old.state = .TimeWait from rests.2]; nofun)
              have waits := Waits.of_rests hR hRows hNB hs0 rests (List.mem_of_getLast? active.2.2.1) active.2.2.2
              exact TcpLayerTopFrameRows.RowSlotWfWith.map_matched (waits.slot fits wf) fun ⟨inc, last, is, given⟩ => ⟨inc, last, by
                cases active.2.2.1.symm.trans last; exact waits.matches is, given⟩
          · refine ⟨facts.recv_ring.sized, facts.send_ring.sized, facts.recv_capacity, facts.send_capacity,
              .of_rings facts.recv_ring facts.send_ring facts.recv_capacity facts.send_capacity facts.early_capacity
                facts.sack_capacity, facts.sack_board, facts.early_runs,
              ?_, ?_, Or.inl facts.keep_alive_ms, Or.inl facts.user_timeout_ms,
              (by rw [facts.default_settings.2]; exact conn.Settings.DEFAULT_keep_alive_bounds.1),
              (by rw [facts.default_settings.2]; exact conn.Settings.DEFAULT_keep_alive_bounds.2),
              by simp [facts.idle, facts.keep_alive_ms, facts.user_timeout_ms], ?_, ?_, ?_, facts.flight_wf.slot,
              fun _ => facts.sending.2.2, (fun _ => ⟨facts.no_text, by rw [facts.retrans, conn.RetransLimits.DEFAULT_eq]⟩),
              fun put => by rw [facts.retrans] at put; simp [conn.RetransLimits.DEFAULT_eq] at put⟩
            · rw [facts.ack_delay]; decide
            · rw [facts.default_settings.1, facts.default_settings.2]
              (rewrite [conn.ChallengeLimit.DEFAULT_eq]; rewrite [conn.Settings.DEFAULT_eq]; rewrite [conn.DEFAULT_CHALLENGE_LIMIT_eq])
              decide
            · intro _
              exact ⟨by rw [facts.owes, facts.reset],
                by rw [facts.timers]; simp [conn.Timers.NONE_eq],
                by rw [facts.cold_mask]; simp [conn.COLD_DEFERRED_eq]⟩
            · intro hlis; rw [facts.state] at hlis; cases hlis
            · intro hft; rw [facts.state] at hft; exact False.elim hft
        closed_inc_ended := fun nm hnm c hc hno =>
          closedInc_resized hRows hClk hR' hnm hc (hRows.closed_inc_ended nm hnm c hc fun ho => hno (owns_back nm c hc ho))
        ungiven_places := ungiven
        unique_tcb := fun i j r1 r2 hij hs1 hs2 hf1 hf2 => by
          rcases back i r1 hs1 with ⟨_, h1, moved1, -⟩ | f1
          · rcases back j r2 hs2 with ⟨_, h2, moved2, -⟩ | f2
            · cases moved1 <;> cases moved2 <;> exact (hRows.unique_tcb i j _ _ hij h1 h2 hf1 hf2 :)
            · rw [f2.state] at hf2; exact False.elim hf2
          · rw [f1.state] at hf1; exact False.elim hf1
        reopen_saved_sync := fun i r c ha => by
          obtain ⟨old, was, moved⟩ := active_back i r c ha
          cases moved <;> exact (hRows.reopen_saved_sync i _ c was :) })
  · -- RecordsInv
    intro i r hs
    rcases back i r hs with ⟨old, hs0, moved, -⟩ | hf
    · cases moved with
      | same => exact hRec i r hs0
      | moved rests _ =>
        have state : old.state = .TimeWait := rests.2
        obtain ⟨c, active, -⟩ := active_of_open hRows hs0 (by rw [state]; nofun)
        exact ⟨(Waits.of_rests hR hRows hNB hs0 rests (List.mem_of_getLast? active.2.2.1) active.2.2.2).records
          active.2.2.1 (hRec i _ hs0).1, .of_four (by rw [show (rehouse old _).state = .TimeWait from state]; trivial)⟩
    · exact ⟨LastRecords.of_not_four (fun four => by rw [hf.state] at four; exact four),
        .of_unnumbered hf.unnumbered hf.empty⟩
  · -- NotBeforeInv
    exact
      { rto_floor := fun i r c ha => by
          obtain ⟨old, was, moved⟩ := active_back i r c ha
          cases moved <;> exact (hNB.rto_floor i _ c was :)
        persist_floor := fun i r c ha => by
          obtain ⟨old, was, moved⟩ := active_back i r c ha
          cases moved <;> exact (hNB.persist_floor i _ c was :)
        persist_at_una := fun i r c ha => by
          obtain ⟨old, was, moved⟩ := active_back i r c ha
          cases moved <;> exact (hNB.persist_at_una i _ c was :)
        time_wait_exact := fun i r c ha => by
          obtain ⟨old, was, moved⟩ := active_back i r c ha
          cases moved <;> exact (hNB.time_wait_exact i _ c was :)
        time_wait_only := fun i r hs hne => by
          rcases back i r hs with ⟨_, hs0, moved, -⟩ | hf
          · cases moved <;> exact (hNB.time_wait_only i _ hs0 hne :)
          · exact ⟨by rw [hf.timers]; simp [conn.Timers.NONE_eq], hf.tw_at_far⟩
        user_timeout_valid := fun i r hs hne => by
          rcases back i r hs with ⟨_, hs0, moved, -⟩ | hf
          · cases moved <;> exact (hNB.user_timeout_valid i _ hs0 hne :)
          · exact absurd hf.user_timeout_at hne
        idle_positive_and_eligible := fun i r hs hne => by
          rcases back i r hs with ⟨_, hs0, moved, -⟩ | hf
          · cases moved <;> exact (hNB.idle_positive_and_eligible i _ hs0 hne :)
          · rw [hf.timers] at hne; simp [conn.Timers.NONE_eq] at hne
        idle_deadlines_exact := fun i r hs => by
          rcases back i r hs with ⟨_, hs0, moved, -⟩ | hf
          · cases moved <;> exact (hNB.idle_deadlines_exact i _ hs0 :)
          · exact ⟨by rw [hf.timers, hf.keep_alive_at, hf.user_timeout_at]; simp [conn.Timers.NONE_eq],
              fun _ => hf.keep_alive_owed, fun _ => ⟨hf.keep_alive_at, hf.user_timeout_at, hf.keep_alive_owed⟩,
              fun hon => (by rw [hf.idle] at hon; cases hon), KaOwedDue.of_no hf.keep_alive_owed⟩
        rtt_min_floor := fun i r hs => by
          rcases back i r hs with ⟨_, hs0, moved, -⟩ | hf
          · cases moved <;> exact (hNB.rtt_min_floor i _ hs0 :)
          · exact ⟨by rw [hf.rtt_config]; decide, hf.rtt_config⟩
        timers_wake_eq := fun i r hs => by
          rcases back i r hs with ⟨_, hs0, moved, -⟩ | hf
          · cases moved <;> exact (hNB.timers_wake_eq i _ hs0 :)
          · rw [hf.timers]; simp [conn.Timers.NONE_eq] }
  · -- DueInv
    exact
      TcpLayerTopFrameHostDue.due_after_rows (Nat.le_refl s.clock.val) (fun _ _ => id) hDue
        (fun i r c ha => by
          obtain ⟨old, was, moved⟩ := active_back i r c ha
          cases moved with
          | same => exact .inr was
          | moved _ _ => exact .inl (TcpLayerTopFrameHostDue.changedDue_of_frame hDue was.1 (fun _ => was) le_rfl (fun _ _ => id)
              (fun _ => (hDue.window_waits i old c was).of_frame id) fun _ => (hDue.resend_kept i old c was).of_frame id))
        (fun i r hs hne => by
          rcases back i r hs with ⟨_, hs0, moved, -⟩ | hf
          · cases moved <;> exact (hDue.pending_reset_tracked i _ hs0 hne :)
          · exact absurd hf.reset hne)

#print axioms swap_keeps

end TcpLayerSettle
