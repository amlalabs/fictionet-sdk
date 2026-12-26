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

/-! # The user timeout closes a row

`timed_out_rel_with_timing`: a row closed at its user timeout keeps `TcpTopRel`, with the log grown by the close and its
report, at the host clock. The tick (`Conn::tick`) and `Conn::end_half_open` both close a row so. -/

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
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopTimersTickCloseIdle

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **A row closed at its user timeout.** `hdue` is what the rules ask of the time. -/
theorem timed_out_rel_with_timing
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
    (hft : HasFourTuple row.state) {bumped : U64}
    (hrow : row1 = TcpLayerTopCloseSpec.closedRow (TcpEffect.timedOutRow
      { row with now := if row.now.val < bumped.val then bumped else row.now }
      (if row.send.una.val < row.send.max.val then .UserTimeout else .Aborted)
      { row.send_buffer with start := 0#usize, len := 0#usize }
      { row.early with len := 0#usize, dropped := 0#u64 }
      { row.sacked with len := 0#usize, dropped := 0#u64 }))
    (hclk : row1.now.val ≤ s.clock.val)
    (hdue : ∀ inc, (cs (slotRecordId at_ row)).getLast? = some inc →
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc →
      (row.state ≠ .TimeWait → row.send.una = row.send.iss → probesAnswered inc.agreed inc.proto = false) →
      (relistens inc.agreed inc.proto = true → TcpEffect.halfOpenPassive row = true) →
      CloseOk inc.agreed inc.proto now.val .timeout ∧
        TimerCloseCond tcpEndpointConfig inc.agreed (entries inc.log) now.val
          (if row.send.una.val < row.send.max.val then TimerCloseKind.idleUserTimeout
            else TimerCloseKind.idleKeepAlive)) :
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
  subst hrow
  have hcause : CloseCause.timeout ≠ .toListenTimeout := fun h0 => by cases h0
  have hcr : CloseReportOf
      (if row.send.una.val < row.send.max.val then conn.CloseReport.UserTimeout
        else conn.CloseReport.Aborted)
      (if row.send.una.val < row.send.max.val then Report.userTimeout else Report.aborted) := by
    by_cases hm : row.send.una.val < row.send.max.val <;> simp [hm, CloseReportOf]
  obtain ⟨hrel, hat, hown, post⟩ := tick_close_rel_of_cs (notHandOff := by decide) (row := row)
    (row1 := TcpLayerTopCloseSpec.closedRow (TcpEffect.timedOutRow
      { row with now := if row.now.val < bumped.val then bumped else row.now }
      (if row.send.una.val < row.send.max.val then .UserTimeout else .Aborted)
      { row.send_buffer with start := 0#usize, len := 0#usize }
      { row.early with len := 0#usize, dropped := 0#u64 }
      { row.sacked with len := 0#usize, dropped := 0#u64 }))
    (adv := false) (fresh := false) (expired := false)
    (cause := .timeout)
    (r := if row.send.una.val < row.send.max.val then Report.userTimeout else Report.aborted)
    (crRow := if row.send.una.val < row.send.max.val then conn.CloseReport.UserTimeout
      else conn.CloseReport.Aborted)
    hRel hR hRows oldNotBefore oldDue hnow hslot hmut hft rfl rfl rfl rfl
    rfl hcr rfl rfl rfl
    rfl rfl rfl (Bool.or_false _).symm hcause (fun _ impossible => by cases impossible)
    ⟨rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
    (fun _ hold _ _ => by
      exact slotInv_after_discard (now := bumped) (ended := some .ConnectionTimedOut) (reports := { row.reports with
        close := if row.send.una.val < row.send.max.val then .UserTimeout else .Aborted,
        pending := true }) row.reset hold hft rfl hclk)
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
      have hcond := hdue inc hlast hrmi hsyn_no_pa hrel_ho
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
  exact ⟨_, hrel, hat, hown, rfl, rfl, rfl, rfl, post⟩

end
end TcpLayerTopTimersTickCloseIdle
