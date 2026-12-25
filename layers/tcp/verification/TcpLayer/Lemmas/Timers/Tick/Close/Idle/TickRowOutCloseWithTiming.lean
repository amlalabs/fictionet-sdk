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
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Close.Helpers.StateOfSnocAbortRstTcbs
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.CloseRfc.EndpointTraceUntimedAndNoPendingAppendTimerClose
import TcpLayer.Lemmas.Timers.CloseRfc.ValidTraceUntimedSnocClosed
import TcpLayer.Lemmas.Timers.Tick.Bridges.TimerExpiryLogKept
import TcpLayer.Lemmas.Timers.Tick.Close.Ka.TickRowKaAbortRelWithTiming
import TcpLayer.Lemmas.Handshake.SynRecv.Relistens
import TcpLayer.Lemmas.Close.NoWireCloseEntries
import TcpLayer.Lemmas.Timers.Tick.Close.Log
import TcpLayer.Lemmas.Timers.Tick.Close.Rel.TickCloseRelWithTiming
import TcpLayer.Lemmas.Timers.Tick.Close.Row
import TcpLayer.Lemmas.Timers.Tick.Close.Slot
import TcpLayer.Lemmas.Timers.Tick.Close.Tw.TickRowTwRelWithTiming
import TcpLayer.Lemmas.Timers.Tick.Host.TickLoopDone
import TcpLayer.Lemmas.Timers.Tick.Rel.Calm
import TcpLayer.Lemmas.Timers.Tick.Rel.Out
import TcpLayer.Lemmas.Timers.Tick.Return.Run
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Row.IdleDueTrueRfc
import TcpLayer.Lemmas.Timers.Tick.Rto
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
open TcpLayerTickRowForTake
open TcpLayerTopTimersTickHost
open TcpLayerTopTimersTickCloseLog
open TcpLayerTopTimersTickCloseSlot
open TcpLayerTopTimersTickCloseRel
open TcpLayerTopTimersTickCloseRow
open TcpLayerTopTimersTickCloseTw
open TcpLayerTopTimersTickRelOut
open TcpLayerTopTimersTickRelCalm
open TcpLayerTopTimersCloseRfc
open TcpLayerTopTimersTickRow (idleUtAtFar IdleCloseDue keepAliveAbortRow_info)
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopTimersTickCloseIdle

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-! # Phase 4 (`TcpLayerTopTimersTickCloseIdle`): the user-timeout close of a row tick

`Conn::tick` (`layers/tcp/src/output.rs` `pub fn tick`) at `now`, the wake reached and
TIME-WAIT not due, runs `idle_due` (`layers/tcp/src/alive.rs`). When the user timeout
is reached (`user_timeout_at`), or `now = FAR` with data outstanding for the user
timeout (`idleUtAtFar`), and the zero-window probes are not answered, `idle_due`
queues `UserTimeout` for outstanding data or `Aborted` for an idle connection,
clears the buffers, and deletes the TCB (`close_row`).
The record logs `timerCloseEntries t .idleUserTimeout` (`.closed t .timeout`, report
`.userTimeout`) or `timerCloseEntries t .idleKeepAlive` (`.closed t .timeout`, report
`.aborted`).

`tick_row_idle_rel_with_timing`: the arrival tick of such a row keeps `TcpTopRel` with the log
grown by those two events, at the host clock, all the host's own.

The RFC lemmas of the user timeout (`idle_due_true_rfc`,
`TcpLayerTopTimersTickBridges.idle_due_true_far_rfc`) ask `probesAnswered = false` while
`SND.UNA = ISS`; `RowMatchesInc.syn_probe_unanswered` gives it.
-/

/-- **The user-timeout close of a row tick.** -/
theorem tick_row_idle_rel_with_timing
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {at_ : Usize} {row row1 : conn.Conn Bf Rn} {now : U64}
    {back : Option (conn.Conn Bf Rn) → Rw}
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    {cs : Nat → List (Inc Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (oldNotBefore : NotBeforeInv deviceMtu mem laws s cs l)
    (oldDue : DueInv deviceMtu mem laws s cs l)
    (hnow : s.clock = now)
    (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back))
    (hrun : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := if now > row.now then now else row.now } now = ok row1)
    (hwake : row.timers.wake.val ≤ now.val ∧ row.timers.wake.val < seq.FAR.val)
    (hntw : ¬ (row.state = conn.State.TimeWait ∧
      ((row.timers.time_wait.val ≤ now.val ∧ row.timers.time_wait.val < seq.FAR.val) ∨
       (now = seq.FAR ∧ row.tw_at_far = true))))
    (noOrphan : TcpEffect.isFinWait2Due row now ≠ true)
    (hut : (row.user_timeout_at.val ≤ now.val ∧ row.user_timeout_at.val < seq.FAR.val) ∨
      idleUtAtFar row now)
    (hcnt_pos : ∀ inc, (cs (slotRecordId at_ row)).getLast? = some inc →
      row.state = .SynReceived → row.send.una.val < row.send.max.val →
      row.retrans.retransmissions ≠ 0#u8 →
      0 < retransmissionTimeouts inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val)) :
    ∃ es, TcpTopRel mem laws config key cookieKey deviceMtu (raiseFlags row1 { s with rows := back (some row1) })
        (l ++ es) h ∧
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At now.val es ∧
      (∀ e ∈ es, TimerMade (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) e) ∧
      row1.generation = row.generation ∧ row1.ends = row.ends ∧ row1.state = .Closed ∧
      es = (closeEntries now.val false false false .timeout
        (if row.send.una.val < row.send.max.val then Report.userTimeout else Report.aborted)).map (closeEv (slotRecordId at_ row) (endsToPair row.ends)) ∧
      ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (toHostLog (l ++ es)) cs' (tcpCookieTags cookieKey) ∧
      RowsInv mem laws config key cookieKey deviceMtu (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      NotBeforeInv deviceMtu mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      DueInv deviceMtu mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      ClosedRecords laws (raiseFlags row1 { s with rows := back (some row1) }) at_ row cs cs' ∧
      OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l es now.val now.val := by
  have hS := slotInv_of_invs hRel.clock_inv hRel.host_queue hRows oldNotBefore oldDue hslot
  have hft : HasFourTuple row.state := by
    rcases hut with ⟨_, hlt⟩ | hfar
    · refine (hS.user_timeout_valid fun he => ?_).2.1
      rw [he] at hlt; exact absurd hlt (lt_irrefl _)
    · exact hfar.2.2.1
  have hlive : row.state ≠ .Closed := fun h0 => by rw [h0] at hft; exact hft
  rw [output_tick_bumped] at hrun
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := tick_premises hS hft
  have hspec := TcpLayerTopTimersTickRto.output_tick_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row now p1 p2 p3 p4 p5 p6 p7 p8 p9 p10
  dsimp only at hspec
  obtain ⟨row', htick, _, _, _, hwk⟩ := hspec
  rw [hrun] at htick
  have h1 : row1 = row' := ok_inj htick
  subst h1
  obtain ⟨closed, rowI, hidl, hct, _⟩ := hwk
    ⟨TcpEffect.tickWakeDue_iff.mpr (Or.inl hwake), hntw, noOrphan⟩
  have hidleR : _ := p10
  obtain ⟨closed', rowI', hI, hct', hcf'⟩ := TcpLayerTopTimersTickRow.idle_due_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    { ({ row with now := if row.now.val < now.val then now else row.now } : conn.Conn Bf Rn) with
      owes := true } now p1 hidleR
  have hpair : (closed, rowI) = (closed', rowI') := ok_inj (hidl.symm.trans hI)
  obtain ⟨hcc, hrr⟩ := Prod.mk.inj hpair
  subst hcc
  subst hrr
  have hct1 : closed = true := by
    cases hc : closed
    · exfalso
      obtain ⟨⟨hn1, hn2, _⟩, _⟩ := hcf' hc
      rcases hut with hu | hu
      · exact hn1 hu
      · exact hn2 hu
    · rfl
  have hrow1 : row1 = rowI := hct hct1
  subst hrow1
  obtain ⟨branch, rs, hrs, hrow⟩ := hct' hct1
  rcases branch with ⟨_, reset, report⟩ | exhausted
  swap
  · exfalso
    rcases hut with reached | far
    · obtain ⟨_, _, _, _, _, _, _, _, _, timeoutFar, _⟩ := exhausted
      have impossible := reached.2
      change row.incarnation.user_timeout_at.val < seq.FAR.val at impossible
      rw [timeoutFar] at impossible
      exact (lt_irrefl _) impossible
    · have impossible := far.2.1
      rw [exhausted.1.2.2.1] at impossible
      exact (lt_irrefl _) impossible
  rw [reset, report] at hrow
  obtain ⟨rs0, hrs0, _, _⟩ := TcpLayerTopTimersTickRow.reopenState_none_total
  have hrs_eq : rs = rs0 := hrs.symm.trans hrs0
  subst hrs_eq
  have hclk : row1.now.val ≤ s.clock.val := by
    rw [hrow]; exact bumped_le hnow (hRel.clock_inv.row_now_le at_ row hslot)
  have hcause : CloseCause.timeout ≠ .toListenTimeout := fun h0 => by cases h0
  have hcr : CloseReportOf
      (if row.send.una.val < row.send.max.val then conn.CloseReport.UserTimeout
        else conn.CloseReport.Aborted)
      (if row.send.una.val < row.send.max.val then Report.userTimeout else Report.aborted) := by
    by_cases hm : row.send.una.val < row.send.max.val <;> simp [hm, CloseReportOf]
  obtain ⟨hrel, hat, hown, post⟩ := tick_close_rel_of_cs (notHandOff := by decide) (row := row) (row1 := row1)
    (adv := false) (fresh := false) (expired := false)
    (cause := .timeout)
    (r := if row.send.una.val < row.send.max.val then Report.userTimeout else Report.aborted)
    (crRow := if row.send.una.val < row.send.max.val then conn.CloseReport.UserTimeout
      else conn.CloseReport.Aborted)
    hRel hR hRows oldNotBefore oldDue hnow hslot hmut hft (by rw [hrow]) (by rw [hrow]) (by rw [hrow]) (by rw [hrow])
    (by rw [hrow]) hcr (by rw [hrow]) (by rw [hrow]) (by rw [hrow])
    (by rw [hrow]) (by rw [hrow]) (by rw [hrow]) (by rw [hrow]; simp) hcause (fun _ impossible => by cases impossible)
    ⟨by rw [hrow], by rw [hrow], by rw [hrow], Or.inl ⟨by rw [hrow], rfl⟩⟩
    (fun _ hold _ _ => by
      refine slotInv_after_discard (now := now) (ended := some .ConnectionTimedOut) (reports := { row.reports with
        close := if row.send.una.val < row.send.max.val then .UserTimeout else .Aborted,
        pending := true }) row.reset hold hft ?_ hclk
      rw [hrow, ← hrs0, conn.ReopenState.NONE_eq]
      cases row.reset <;> rfl)
    (fun inc net hold hlast hrmi hnet htr0 htimes => by
      have hsyn_no_pa (live : row.state ≠ .TimeWait) : row.send.una = row.send.iss →
          probesAnswered inc.agreed inc.proto = false := fun hsyn => by
        cases hpa : probesAnswered inc.agreed inc.proto
        · rfl
        · obtain ⟨_, hpaY⟩ := ((hrmi.alive_sync hft).2.2.1 live).mpr hpa
          rw [hrmi.syn_probe_unanswered hft hsyn] at hpaY
          cases hpaY
      have hrel_ho : relistens inc.agreed inc.proto = true → TcpEffect.halfOpenPassive row = true := by
        intro hrel
        have hph : phase inc.agreed inc.proto = .synReceived := by
          unfold relistens at hrel
          cases hp : phase inc.agreed inc.proto <;> simp [hp] at hrel ⊢
        have hsr : row.state = .SynReceived := by
          rw [hrmi.phase_eq] at hph
          cases hs : row.state <;> simp [rowPhase, hs] at hph ⊢
          split_ifs at hph
        have hret := (TcpLayerTopInv.relistens_of_row hrmi hsr
          (TcpLayerTopNoWireClose.no_wire_close_of_hostReads hR hRel.only_logged hrmi.in_names (List.mem_of_getLast? hlast))).symm.trans hrel
        exact (TcpEffect.halfOpenPassive_iff row).mpr ⟨hsr, hret⟩
      have hcnt_pos' : TcpEffect.halfOpenPassive row = true → row.send.una.val < row.send.max.val →
          row.incarnation.retrans.retransmissions ≠ 0#u8 →
          0 < retransmissionTimeouts inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val) :=
        fun hho hlt hnz => hcnt_pos inc hlast ((TcpEffect.halfOpenPassive_iff row).mp hho).1 hlt hnz
      have hcond : CloseOk inc.agreed inc.proto now.val .timeout ∧
          TimerCloseCond tcpEndpointConfig inc.agreed (entries inc.log) now.val
            (if row.send.una.val < row.send.max.val then TimerCloseKind.idleUserTimeout
              else TimerCloseKind.idleKeepAlive) := by
        rcases hut with ⟨hle, hlt⟩ | hfar
        · have hne : row.user_timeout_at ≠ seq.FAR := fun he => by
            rw [he] at hlt; exact absurd hlt (lt_irrefl _)
          have hidle_on : row.idle = conn.Idle.On := by
            cases hi : row.idle with
            | On => rfl
            | Off => exact absurd ((p10.2.1 hi).2) hne
          have hut_eq := (p10.2.2 hidle_on).2
          have hnot_tw : row.state ≠ conn.State.TimeWait := fun htws => by
            rw [hut_eq] at hlt; unfold userTimeoutDeadline at hlt; simp [htws] at hlt
          exact TcpLayerTopTimersTickRow.idle_due_true_rfc now hrmi hidle_on hle hlt hut_eq
            (hS.user_timeout_valid hne).1 hft (p1 hft) p2 p3 hnot_tw
            (fun hon hmax => (hrmi.retrans_sync hft hmax).2.1 hon) (hsyn_no_pa hnot_tw)
            hrel_ho hcnt_pos'
        · have hidle_iff := hold.slot_wf.idle_off_iff
          have hft4 := hold.slot_wf.connected
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hos, _⟩ :=
            hft4 hft
          have hrnow := hold.row_now_le
          rw [hnow] at hrnow
          have hm : row.send.una.val < row.send.max.val := hfar.2.2.2.2.2.2.1
          simp only [hm, ↓reduceIte]
          exact TcpLayerTopTimersTickBridges.idle_due_true_far_rfc now hrmi hfar hidle_iff (p1 hft) p3
            (Nat.le_trans hos hrnow) (hsyn_no_pa hfar.2.2.2.1) hrel_ho hcnt_pos'
      have hkind : closeEntries now.val false false false .timeout
          (if row.send.una.val < row.send.max.val then Report.userTimeout else Report.aborted) =
          timerCloseEntries now.val
            (if row.send.una.val < row.send.max.val then TimerCloseKind.idleUserTimeout
              else TimerCloseKind.idleKeepAlive) := by
        by_cases hm : row.send.una.val < row.send.max.val <;> simp only [hm, ↓reduceIte] <;> rfl
      have hcause' : timerCloseCause
          (if row.send.una.val < row.send.max.val then TimerCloseKind.idleUserTimeout
            else TimerCloseKind.idleKeepAlive) = .timeout := by
        by_cases hm : row.send.una.val < row.send.max.val <;> simp only [hm, ↓reduceIte] <;> rfl
      have hrfc := endpointTraceUntimed_and_noPending_append_timer_close
        (tcpLocalConfigOf config.receive_bytes deviceMtu) key net 0 tcpEndpointConfig inc.agreed
        (entries inc.log) inc.start.isReopened now.val _ htr0 hrmi.no_pending_obl
        htimes hrmi.no_abort_call ?_ hcond.2
      · rw [hkind]
        exact ⟨hrfc.1, hrfc.2.1, hrfc.2.2.2.2.2.1, hrfc.2.2.2.2.2.2⟩
      · obtain ⟨_, _, hsla, hsofa⟩ := hrmi.state_sync hft
        rw [proj_timerCloseEntries, hcause']
        exact validTraceUntimed_snoc_closed _ _ net 0 inc.agreed inc.proto now.val .timeout
          htr0.2.2.2.2.1 (TcpLayerTopHandshakeReclaim.entry_time_le_of_proj htimes)
          hrmi.not_ended hrmi.not_awaiting_rst hrmi.not_pending_abort
          (fun h1 h2 => by
            rw [hsla] at h1; rw [hsofa] at h2
            cases hs : row.state <;> simp [hs] at h1 h2)
          (fun h1 _ => by
            have h2 : timeWait inc.agreed inc.proto = false := hcond.1
            rw [h1] at h2; cases h2)
          hcond.1)
  exact ⟨_, hrel, hat, hown, by rw [hrow], by rw [hrow], by rw [hrow], rfl, post⟩

#print axioms tick_row_idle_rel_with_timing
/-- The orphan deadline closes the selected row and preserves its pending reports. -/
theorem tick_row_orphan_rel_with_timing
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {at_ : Usize} {row row1 : conn.Conn Bf Rn} {now : U64}
    {back : Option (conn.Conn Bf Rn) → Rw} {cs : Nat → List (Inc Msg)}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (notBefore : NotBeforeInv deviceMtu mem laws s cs l) (dueBefore : DueInv deviceMtu mem laws s cs l)
    (clock : s.clock = now) (slot : SlotSome mem s at_ row)
    (mutableRead : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ =
      ok (some row, back))
    (run : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := if now > row.now then now else row.now } now = ok row1)
    (due : TcpEffect.isFinWait2Due row now = true)
    (history : ∀ inc, (cs (slotRecordId at_ row)).getLast? = some inc →
      OrphanDeadlineMatches row inc) :
    let events := (orphanCloseEntries now.val).map (closeEv (slotRecordId at_ row) (endsToPair row.ends))
    let next := raiseFlags row1 { s with rows := back (some row1) }
    row1.state = .Closed ∧ TcpTopRel mem laws config key cookieKey deviceMtu next (l ++ events) h ∧
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At now.val events ∧
      (∀ e ∈ events, TimerMade (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) e) ∧
      ∃ cs', HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
          (toHostLog (l ++ events)) cs' (tcpCookieTags cookieKey) ∧
        RowsInv mem laws config key cookieKey deviceMtu next cs' (l ++ events) ∧
        NotBeforeInv deviceMtu mem laws next cs' (l ++ events) ∧
        DueInv deviceMtu mem laws next cs' (l ++ events) ∧
        ClosedRecords laws next at_ row cs cs' ∧
        OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l events now.val now.val := by
  have inv := slotInv_of_invs rel.clock_inv rel.host_queue rows notBefore dueBefore slot
  obtain ⟨_, state, deadline⟩ := TcpEffect.isFinWait2Due_iff.mp due
  have live : HasFourTuple row.state := by
    change row.incarnation.state = .FinWait2 at state
    show HasFourTuple row.incarnation.state
    rw [state]; trivial
  have wake : TcpEffect.tickWakeDue row now = true := by
    apply TcpEffect.tickWakeDue_iff.mpr
    exact deadline.imp (fun atDeadline => ⟨inv.wake_le_time_wait.trans atDeadline.1,
      lt_of_le_of_lt inv.wake_le_time_wait atDeadline.2⟩) id
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := tick_premises inv live
  obtain ⟨out, step, _, _, discards, _⟩ := TcpLayerTopTimersTickRto.output_tick_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row now p1 p2 p3 p4 p5 p6 p7 p8 p9 p10
  rw [output_tick_bumped, step] at run
  have installed := ok_inj run
  subst row1
  have notTw : ¬ TcpLayerTopTimersTickReturnRun.TwDue row now := by
    intro tw
    have impossible := state.symm.trans tw.1
    cases impossible
  have deleted := discards ⟨wake, notTw, due⟩
  rw [TcpEffect.flush_and_close_eq, TcpLayerTopCloseSpec.close_row_spec] at deleted
  have rowEq := (ok_inj deleted).symm
  unfold TcpLayerTopCloseSpec.closedRow TcpEffect.discardedRow at rowEq
  have stateOut : out.state = .Closed := by rw [rowEq]
  have reports : out.reports = row.reports := by rw [rowEq]
  have pending : out.reports.pending = true ↔ rowPendingReports out ≠ [] := by
    obtain ⟨_, _, _, reportFlags, _⟩ := rel.host_queue.pending_reports_match
    simpa only [rowPendingReports, reports] using reportFlags at_ row slot
  dsimp only
  refine ⟨stateOut, tick_close_rel_of_entries (notHandOff := by decide) (cause := .orphanExpired) rel reads rows notBefore
    dueBefore clock slot mutableRead live (by rw [rowEq]) (by rw [rowEq]) (by rw [rowEq])
    (by rw [rowEq]) stateOut ?_ rfl ⟨[_], _, [], rfl, rfl, rfl⟩ ?_ pending (fun incompatible => by cases incompatible)
    (fun _ incompatible => by cases incompatible)
    ⟨by rw [rowEq], by rw [rowEq], by rw [rowEq], Or.inr (Or.inl ⟨by rw [rowEq], by decide, by decide⟩)⟩
    ?_ ?_⟩
  · intro e event
    simp only [orphanCloseEntries, List.mem_cons, List.not_mem_nil, or_false] at event
    rcases event with rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    · exact Or.inr (Or.inl ⟨_, rfl⟩)
  · intro prs old nodup belongs
    have same : rowPendingReports out = rowPendingReports row := by
      simp only [rowPendingReports, reports]
    refine ⟨prs, ?_, nodup, fun n r => ?_⟩
    · change pendingReportsFrom [] _ = some prs at old ⊢
      rw [pendingReportsFrom_append, old]
      rfl
    · by_cases nameEq : n = slotRecordId at_ row
      · subst n
        simpa [same] using belongs r
      · simp [nameEq]
  · intro _ held _ _
    refine slotInv_after_discard (now := now) (ended := row.incarnation.ended) (reports := row.reports) row.reset held live rowEq ?_
    rw [rowEq]
    exact bumped_le clock (rel.clock_inv.row_now_le at_ row slot)
  · intro inc net _ last matched _ trace times
    have expired := TcpLayerTopTimersTickCloseRow.OrphanDeadlineMatches.expiry (history inc last) due
    have valid : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes deviceMtu) key net 0 inc.agreed
        (proj (entries inc.log ++ orphanCloseEntries now.val)) := by
      rw [show orphanCloseEntries now.val = timerCloseEntries now.val .orphanExpired from rfl,
        proj_timerCloseEntries]
      have ⟨tw, _, lastAckState, _⟩ := matched.state_sync live
      have state' : row.state = .FinWait2 := state
      rw [state'] at tw lastAckState
      exact validTraceUntimed_snoc_closed _ _ net 0 inc.agreed inc.proto now.val .orphanExpired
        trace.2.2.2.2.1 (TcpLayerTopHandshakeReclaim.entry_time_le_of_proj times)
        matched.not_ended matched.not_awaiting_rst matched.not_pending_abort
        (fun impossible _ => by rw [lastAckState] at impossible; cases impossible)
        (fun impossible _ => by rw [tw] at impossible; cases impossible)
        expired.finWait2_before_expiry
    have extended := endpointTraceUntimed_and_noPending_append_timer_close
      (tcpLocalConfigOf config.receive_bytes deviceMtu) key net 0 tcpEndpointConfig inc.agreed
      (entries inc.log) inc.start.isReopened now.val .orphanExpired trace matched.no_pending_obl
      times matched.no_abort_call valid expired
    exact ⟨extended.1, extended.2.1, extended.2.2.2.2.2.1, extended.2.2.2.2.2.2⟩

/-- The closing timer branches in the order the native tick selects them. -/
def TickCloseAt (cs : Nat → List (Inc Msg)) (at_ : Usize) (row : conn.Conn Bf Rn) (now : U64) : Prop :=
  let timeWait := TcpLayerTopTimersTickReturnRun.TwDue row now
  timeWait ∨ (TcpEffect.isFinWait2Due row now = true ∧
    (∀ inc, (cs (slotRecordId at_ row)).getLast? = some inc → OrphanDeadlineMatches row inc)) ∨
    ((row.timers.wake.val ≤ now.val ∧ row.timers.wake.val < seq.FAR.val) ∧ ¬ timeWait ∧
      TcpEffect.isFinWait2Due row now ≠ true ∧
      IdleCloseDue row now ∧
      (∀ inc, (cs (slotRecordId at_ row)).getLast? = some inc →
        row.state = .SynReceived → row.send.una.val < row.send.max.val →
        row.retrans.retransmissions ≠ 0#u8 →
        0 < retransmissionTimeouts inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val)))

/-- Read the closed row and its records for a closing timer branch. -/
theorem tick_row_out_close_with_timing {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row : conn.Conn Bf Rn} {now : U64} {closed : Bool}
    {cs : Nat → List (Inc Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (oldNotBefore : NotBeforeInv deviceMtu mem laws s cs l)
    (oldDue : DueInv deviceMtu mem laws s cs l)
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (clock : s.clock = now) (slot : SlotSome mem s at_ row)
    (closes : TickCloseAt cs at_ row now)
    (tick : Tcp.tick_row_for_take mem s at_ now = ok (closed, s')) :
    closed = true ∧ TickRowOut mem laws config key cookieKey deviceMtu s l h at_ row now closed s' ∧
      ∃ es, TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ es) h ∧
        (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At now.val es ∧
        (∀ e ∈ es, TimerMade (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) e) ∧
        ∃ cs',
        HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs' (tcpCookieTags cookieKey) ∧
        RowsInv mem laws config key cookieKey deviceMtu (s') cs' (l ++ es) ∧
        NotBeforeInv deviceMtu mem laws (s') cs' (l ++ es) ∧
        DueInv deviceMtu mem laws (s') cs' (l ++ es) ∧
        ClosedRecords laws (s') at_ row cs cs' ∧
        OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l es now.val now.val := by
  have inv := slotInv_of_invs rel.clock_inv rel.host_queue hRows oldNotBefore oldDue slot
  have live : HasFourTuple row.state := by
    dsimp only [TickCloseAt] at closes
    rcases closes with tw | ⟨orphan, _⟩ | ⟨_, _, _, (timeout | far) | exhausted, _⟩
    · rw [tw.1]; trivial
    · have state : row.state = .FinWait2 := TcpEffect.isFinWait2Due_state orphan
      rw [state]; trivial
    · refine (inv.user_timeout_valid fun eq => ?_).2.1
      exact (lt_irrefl _) (eq ▸ timeout.2)
    · exact far.2.2.1
    · obtain ⟨idle, _, off, on, _⟩ := inv.idle_deadlines_exact
      exact (keepAliveAbortRow_info row now exhausted
        ⟨idle, fun h => ⟨(off h).1, (off h).2.1⟩, on⟩).2.2.2.1
  have dispatch : (row.timers.wake.val ≤ now.val ∧ row.timers.wake.val < seq.FAR.val) ∨
      (now = seq.FAR ∧ row.tw_at_far = true) := by
    dsimp only [TickCloseAt] at closes
    have trigger (reached : row.timers.time_wait.val ≤ now.val ∧ row.timers.time_wait.val < seq.FAR.val) :=
      And.intro (inv.wake_le_time_wait.trans reached.1) (lt_of_le_of_lt inv.wake_le_time_wait reached.2)
    rcases closes with ⟨_, reached | far⟩ | ⟨orphan, _⟩ | ⟨wake, _, _⟩
    · exact Or.inl (trigger reached)
    · exact Or.inr far
    · exact (TcpEffect.isFinWait2Due_iff.mp orphan).2.2.imp trigger id
    · exact Or.inl wake
  obtain ⟨_, back, read, readMut⟩ := laws.rows.1 s.rows at_
  have mutableRead : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back) := by
    obtain ⟨_, _, _, slotRead⟩ := slot
    rw [read] at slotRead
    rw [readMut, ok_inj slotRead]
  obtain ⟨row1, actual⟩ := output_tick_exists
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst now inv live
  have run := (output_tick_bumped _ _ _ _ row now).trans actual
  have step : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row now row1 := by
    simpa [TickRun, dispatch] using run
  have outcome : ∃ es, TcpTopRel mem laws config key cookieKey deviceMtu (raiseFlags row1 { s with rows := back (some row1) })
      (l ++ es) h ∧ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At now.val es ∧
      (∀ e ∈ es, TimerMade (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) e) ∧ row1.state = .Closed ∧
      ∃ cs',
        HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs' (tcpCookieTags cookieKey) ∧
        RowsInv mem laws config key cookieKey deviceMtu (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
        NotBeforeInv deviceMtu mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
        DueInv deviceMtu mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
        ClosedRecords laws (raiseFlags row1 { s with rows := back (some row1) }) at_ row cs cs' ∧
        OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l es now.val now.val := by
    dsimp only [TickCloseAt] at closes
    rcases closes with tw | ⟨orphan, history⟩ | ⟨wake, notTw, noOrphan, timeout | exhausted, hcnt_pos⟩
    · obtain ⟨es, holds, atNow, own, _, _, state, _, post⟩ :=
        tick_row_tw_rel_with_timing rel hR hRows oldNotBefore oldDue clock slot mutableRead run tw
      exact ⟨es, holds, atNow, own, state, post⟩
    · obtain ⟨state, holds, atNow, own, post⟩ :=
        tick_row_orphan_rel_with_timing rel hR hRows oldNotBefore oldDue clock slot mutableRead run orphan history
      exact ⟨_, holds, atNow, own, state, post⟩
    · obtain ⟨es, holds, atNow, own, _, _, state, _, post⟩ :=
        tick_row_idle_rel_with_timing rel hR hRows oldNotBefore oldDue clock slot mutableRead run wake notTw noOrphan timeout hcnt_pos
      exact ⟨es, holds, atNow, own, state, post⟩
    · obtain ⟨es, holds, atNow, own, _, _, state, post⟩ :=
        TcpLayerTopTimersTickCloseKa.tick_row_ka_abort_rel_with_timing
          rel hR hRows oldNotBefore oldDue clock slot mutableRead run wake notTw noOrphan exhausted
      exact ⟨es, holds, atNow, own, state, post⟩
  obtain ⟨es, holds, atNow, own, state, post⟩ := outcome
  have selected := tick_row_for_take_spec mem s at_ now row row1 back mutableRead step
  have same := ok_inj (tick.symm.trans selected)
  have installedEq : s' = raiseFlags row1 { s with rows := back (some row1) } :=
    congrArg Prod.snd same
  have closedEq : closed = true := (congrArg Prod.fst same).trans ((stateClosed_iff _).mpr state)
  refine ⟨closedEq, tick_row_out_of_due slot mutableRead dispatch step (Or.inr state) ⟨es, holds, atNow, own_of_timerMade own⟩ tick, es, ?_, atNow, own, ?_⟩
  · simpa only [installedEq] using holds
  · simpa only [installedEq] using post

#print axioms tick_row_out_close_with_timing
end
end TcpLayerTopTimersTickCloseIdle
