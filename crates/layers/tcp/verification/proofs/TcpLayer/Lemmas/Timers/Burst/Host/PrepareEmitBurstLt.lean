import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Residual.DeferredHostInputsOfRowsInvPlus
import TcpLayer.Lemmas.Timers.Burst.ClearDeferredBurstLt
import TcpLayer.Lemmas.Timers.Burst.ResetChosenProgress
import TcpLayer.Lemmas.Timers.Burst.WriteChosenRetryBurstLt
import TcpLayer.Lemmas.Timers.Burst.Host.BuildHeaderLen
import TcpLayer.Lemmas.Timers.Burst.Host.PrepareRowPayloadBound
import TcpLayer.Lemmas.Timers.Burst.Host.PreparedSend
import TcpLayer.Lemmas.Timers.Burst.Host.RefusedPreparedRow
import TcpLayer.Lemmas.Timers.Burst.Host.TooLargeBurstLt
import TcpLayer.Effect.Tcp.LayerThenGrows
import TcpLayer.Lemmas.Timers.Burst.Grown
import TcpLayer.Effect.Tcp.PutsOff
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Lex6Le
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.Facts
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Facts.SentCursorTimeout
import TcpLayer.Lemmas.Timers.Burst.TakeOwedBurstLt
import TcpLayer.Lemmas.Timers.Row.Emit.PreparedSentPostPathMss
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Effect.Tcp.LayerUnsentNotRow
import TcpLayer.Lemmas.Timers.Burst.Host.TooLargeLoweredBurstLt
import TcpLayer.Effect.Icmp.LimitSegmentKept

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopTimersBurst
open TcpLayerStepClock
  TcpLayerTopTimersBurstRows TcpLayerTopTimersBurstSent TcpLayerTopTimersProgress

open TcpLayerTopTimersDeferred (clear_deferred_spec)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersBurstHost

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- A segment written lowers the burst. -/
theorem prepare_write_burst_lt {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s' s'' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading))
    (out out' : Slice U8)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (nextRel : TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key cookieKey deviceMtu s' (l ++ es) h)
    (hlen : out.length = hd.len.val)
    (hemit : Tcp.write_chosen mem s' now out = ok (s'', out')) :
    retryBurst mem s'' < retryBurst mem s := by
  obtain ⟨_, bound, chosen⟩ := prepare_retry_flight_spec now hRel hprep
  rcases chosen hd rfl with reset | ⟨at_, row, selected, present, ready⟩
  · exact (retryBurst_lt_of_burst mem
      (write_chosen_reset_progress mem s' s'' now out out' reset hemit).burst_lt).trans_le bound
  · have keepSlot := present
    obtain ⟨n, counted, index, entry⟩ := present
    exact (write_chosen_row_retry_burst_lt mem laws.rows s' s'' now out out' at_ n row
      selected counted index entry
      (fun bw out2 hwr => write_ok_of_built _ _ _ _ row s'.built.plan s'.built out out2 bw
        ready.cold_tx_sound ready.tx_ok ready.built_ok (by rw [hlen, ready.len_eq]) hwr)
      (fun _ sent => prepared_sent_row_progress ready (.of_prepared hprep nextRel selected keepSlot ready.live) sent
        (TcpLayerTopTimersRowEmit.prepared_sent_post_of_run now hd hRel hprep nextRel.toRel
          selected keepSlot (by obtain ⟨_, _, rows', _, _⟩ := nextRel.witness; exact (rows'.1.slot_wf at_ row keepSlot).planning.bounds) sent))
      hemit).trans_le bound

/-- A segment refused and lost lowers the burst. -/
theorem prepare_refused_burst_lt {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s' s'' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading))
    (f : fictionet_interface_datagrams.SendRefusal)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (nextRel : TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key cookieKey deviceMtu s' (l ++ es) h)
    (lost : ¬ TcpEffect.PutsOff s' f)
    (run : TcpEffect.Tcp.refusedChosen mem s' now f = ok s'') :
    retryBurst mem s'' < retryBurst mem s := by
  obtain ⟨_, bound, chosen⟩ := prepare_retry_flight_spec now hRel hprep
  have rowSent : ∀ {at_ : Usize} {row : conn.Conn Bf Rn}, s'.prepared = .Row at_ → SlotSome mem s' at_ row →
      PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built hd.len →
      ∀ next, output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst (rowAtClock (effNow s' now) row) s'.built (effNow s' now) = ok next →
        TcpLayerTopTimersRowEmit.SentCorePreserved (rowAtClock (effNow s' now) row) next ∧
        TcpLayerTopTimersRowEmit.SentFlightPost (runsLaw laws) mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst (rowAtClock (effNow s' now) row) next s'.built.plan :=
    fun {at_} {row} selected present _ _ sent => TcpLayerTopTimersRowEmit.prepared_sent_post_of_run_resolution_fields now hd hRel hprep nextRel.toRel
      selected present (by obtain ⟨_, _, rows', _, _⟩ := nextRel.witness; exact (rows'.1.slot_wf at_ row present).planning.bounds)
      row.incarnation.send_cold.path_mss row.incarnation.wait_v6 row.incarnation.soft_error row.changed row.reports sent
  cases f with
  | Arguments | NoRoute | LocalNetwork =>
    replace run : Tcp.unsent_chosen mem s' now = ok s'' := by
      dsimp only [TcpEffect.Tcp.refusedChosen] at run
      first
      | exact run
      | split at run <;> first | exact run | exact (lost ⟨⟨_, ‹_›⟩, by simp⟩).elim
    rcases chosen hd rfl with reset | ⟨at_, row, selected, present, ready⟩
    · exact lt_of_lt_of_le
        (retryBurst_lt_of_burst mem (unsent_chosen_reset_progress mem s' s'' now reset run).burst_lt) bound
    · exact lt_of_lt_of_le (refused_prepared_row laws.rows selected present ready
        (.of_prepared hprep nextRel selected present ready.live)
        (rowSent selected present ready) run) bound
  | AddressUnreachable6 =>
    rcases chosen hd rfl with reset | ⟨at_, row, selected, present, ready⟩
    · have refused : Tcp.unsent_chosen mem s' now = ok s'' :=
        (TcpEffect.Tcp.refused_not_row mem s' now .AddressUnreachable6
          (fun _ same => by rw [reset] at same; cases same)).symm.trans run
      exact (retryBurst_lt_of_burst mem
        (unsent_chosen_reset_progress mem s' s'' now reset refused).burst_lt).trans_le bound
    · obtain ⟨n, counted, index, observed⟩ := present
      obtain ⟨entry, put, read, edit⟩ := laws.rows.1 s'.rows at_
      obtain rfl : entry = some row := TcpLayerScoreboard.ok_inj (read.symm.trans observed)
      let failed := TcpEffect.failedResolutionRow row
      let marked : Tcp M Bf Rn Rw Ow :=
        { s' with
          rows := put (some failed)
          reports_owed := s'.reports_owed || failed.reports.pending }
      have refused : Tcp.unsent_chosen mem marked now = ok s'' :=
        (TcpEffect.Tcp.refused_unreachable_row mem s' now selected edit).symm.trans run
      obtain ⟨countBack, readBack⟩ := laws.rows.2.1 s'.rows at_ row put edit failed
      have atRow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row marked.rows at_ =
          ok (some failed) := by
        change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (put (some failed)) at_ = _
        rw [readBack at_]; simp
      have otherRows : ∀ j, j ≠ at_ →
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row marked.rows j =
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j := by
        intro j other
        change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (put (some failed)) j = _
        rw [readBack j]; simp [other]
      have sameBurst : retryBurst mem marked = retryBurst mem s' :=
        retryBurst_row_same mem (s' := marked) rfl rfl rfl counted (countBack.trans counted)
          index observed atRow otherRows rfl (fun _ => rfl) rfl rfl rfl rfl
      have flight : RowFlightWf (runsLaw laws) row := by
        obtain ⟨_, _, rows', _, _⟩ := nextRel.witness
        exact (rows'.1.slot_wf at_ row ⟨n, counted, index, observed⟩).planning.bounds
      have send := PreparedSend.of_prepared hprep nextRel (row := row) selected ⟨n, counted, index, observed⟩ ready.live
      have failedReady : PreparedRowReady _ _ _ _ failed s'.built hd.len :=
        ready.resolution_fields 0#u128 failed.incarnation.soft_error failed.changed failed.reports
      have less := refused_prepared_row laws.rows (s := marked) selected
        ⟨n, countBack.trans counted, index, atRow⟩ failedReady
        ⟨⟨send.clocks.handoff, send.clocks.clock, send.clocks.probes⟩, send.clock, send.cap, send.starts⟩
        (fun _ sent =>
          TcpLayerTopTimersRowEmit.prepared_sent_post_of_run_resolution_fields now hd
            hRel hprep nextRel.toRel selected ⟨n, counted, index, observed⟩ flight
            row.incarnation.send_cold.path_mss 0#u128 failed.incarnation.soft_error
            failed.changed failed.reports sent) refused
      exact less.trans_le (sameBurst.trans_le bound)
  | TooLarge limit =>
    change Tcp.too_large_chosen mem s' now (.Segment limit) = ok s'' at run
    rcases chosen hd rfl with reset | ⟨at_, row, selected, present, ready⟩
    · rw [TcpEffect.Tcp.too_large_chosen_eq, reset] at run
      exact lt_of_lt_of_le
        (retryBurst_lt_of_burst mem (unsent_chosen_reset_progress mem s' s'' now reset run).burst_lt) bound
    · have send := PreparedSend.of_prepared hprep nextRel selected present ready.live
      obtain ⟨n, counted, index, observed⟩ := present
      exact lt_of_lt_of_le (too_large_row_retry_burst_lt laws.rows selected counted index observed ready send
        (fun next sent => by
          refine ⟨?_, sent_next_le_max _ _ _ _ (effNow s' now)
            (rowAtClock (effNow s' now) row)
            next s'.built ready.next_max sent⟩
          cases prepared_sent_row_progress ready send sent
              (rowSent selected ⟨n, counted, index, observed⟩ ready next sent) with
          | ordinary less => exact .ordinary less
          | repair work mss shrinks => exact .repair work mss shrinks)
        (by obtain ⟨_, _, rows', _, _⟩ := nextRel.witness
            exact (rows'.1.slot_wf at_ row ⟨n, counted, index, observed⟩).planning.bounds) run) bound

/-- `emit` lowers the burst. -/
theorem prepare_emit_burst_lt {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s' s'' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading))
    (out out' : Slice U8)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (nextRel : TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key cookieKey deviceMtu s' (l ++ es) h)
    (hlen : out.length = hd.len.val)
    (hemit : (tcpTakes mem).LayerInst.emit s' now out = ok (s'', out')) :
    retryBurst mem s'' < retryBurst mem s := by
  obtain ⟨_, write, grow⟩ := TcpEffect.Tcp.layer_emit_ok.mp hemit
  rw [TcpLayerFlight.grow_sent_retryBurst laws grow]
  exact prepare_write_burst_lt now hd out out' hRel hprep nextRel hlen write

/-- `unsent` lowers the burst when it loses the segment. -/
theorem prepare_unsent_burst_lt {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s' s'' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading))
    (f : fictionet_interface_datagrams.SendRefusal)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (nextRel : TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key cookieKey deviceMtu s' (l ++ es) h)
    (lost : ¬ TcpEffect.PutsOff s' f)
    (hunsent : (tcpTakes mem).LayerInst.unsent s' now f = ok s'') :
    retryBurst mem s'' < retryBurst mem s := by
  obtain ⟨_, refuse, grow⟩ := TcpEffect.Tcp.layer_unsent_ok.mp hunsent
  rw [TcpLayerFlight.grow_sent_retryBurst laws grow]
  exact prepare_refused_burst_lt now hd f hRel hprep nextRel lost refuse

#print axioms prepare_emit_burst_lt
#print axioms prepare_unsent_burst_lt

end TcpLayerTopTimersBurstHost
