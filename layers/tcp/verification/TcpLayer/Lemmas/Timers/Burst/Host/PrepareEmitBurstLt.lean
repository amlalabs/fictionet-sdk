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
import TcpLayer.Lemmas.Timers.Burst.ClearDeferredBurstLt
import TcpLayer.Lemmas.Timers.Burst.ResetChosenProgress
import TcpLayer.Lemmas.Timers.Burst.WriteChosenRetryBurstLt
import TcpLayer.Lemmas.Timers.Burst.Host.BuildHeaderLen
import TcpLayer.Lemmas.Timers.Burst.Host.PrepareRowPayloadBound
import TcpLayer.Lemmas.Timers.Burst.Host.RefusedPreparedRow
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Lex6Le
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.Facts
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Facts.SentCursorTimeout
import TcpLayer.Lemmas.Timers.Burst.TakeOwedBurstLt
import TcpLayer.Lemmas.Timers.Row.Emit.EmitRowWireSpec
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Effect.Tcp.LayerUnsentNotRow
import TcpLayer.Lemmas.Timers.Burst.Host.TooLargeLoweredBurstLt
import TcpLayer.Effect.Icmp.LimitSegmentKept
import TcpLayer.Lemmas.Timers.Row.Emit.PreparedSentPostPathMss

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

theorem prepare_emit_burst_lt {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' s'' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (out out' : Slice U8)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (nextRel : TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ es) h)
    (hlen : out.length = hd.len.val)
    (hemit : (tcpTakes mem).LayerInst.emit s' now out = ok (s'', out')) :
    retryBurst mem s'' < retryBurst mem s := by
  change Tcp.write_chosen mem s' now out = ok (s'', out') at hemit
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
      (fun _ sent => prepared_sent_row_progress ready sent
        (TcpLayerTopTimersRowEmit.prepared_sent_post_of_run now hd hRel hprep nextRel
          selected keepSlot (by obtain ⟨_, _, rows', _⟩ := nextRel.witness; exact (rows'.slot_wf at_ row keepSlot).planning.bounds) sent))
      hemit).trans_le bound

theorem prepare_unsent_burst_lt {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' s'' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (f : fictionet_interface_datagrams.SendRefusal)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (nextRel : TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ es) h)
    (hunsent : (tcpTakes mem).LayerInst.unsent s' now f = ok s'') :
    retryBurst mem s'' < retryBurst mem s := by
  change Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent mem s' now f = ok s''
    at hunsent
  obtain ⟨_, bound, chosen⟩ := prepare_retry_flight_spec now hRel hprep
  rcases chosen hd rfl with reset | ⟨at_, row, selected, present, ready⟩
  · have terminal : Tcp.unsent_chosen mem s' now = ok s'' := by
      rw [← TcpEffect.Tcp.layer_unsent_not_row mem s' now f (fun r hr => by rw [reset] at hr; cases hr)]
      exact hunsent
    exact lt_of_lt_of_le
      (retryBurst_lt_of_burst mem (unsent_chosen_reset_progress mem s' s'' now reset terminal).burst_lt) bound
  · rw [TcpEffect.Tcp.layer_unsent_eq] at hunsent
    have run : (∀ limit, f ≠ .TooLarge limit) → Tcp.unsent_chosen mem s' now = ok s'' := by
      intro notLarge
      cases f with
      | TooLarge limit => exact absurd rfl (notLarge limit)
      | Arguments | NoRoute | LocalNetwork => exact hunsent
    by_cases large : ∃ limit, f = .TooLarge limit
    · obtain ⟨limit, rfl⟩ := large
      have refused : Tcp.too_large_chosen mem s' now (.Segment limit) = ok s'' := hunsent
      obtain ⟨n, counted, index, entry⟩ := present
      obtain ⟨found, back, rowRead, mutRead⟩ := laws.rows.1 s'.rows at_
      obtain rfl : found = some row := ok_inj (rowRead.symm.trans entry)
      obtain ⟨checked, limited, _, taken⟩ :=
        too_large_chosen_row_readback selected mutRead refused
      by_cases lower : checked.incarnation.agreed.send_mss < row.incarnation.agreed.send_mss
      · simp only [lower, ↓reduceIte] at taken
        have stepped : TcpLayerStepClock.stepped
            { s' with rows := back (some checked), prepared := .Nothing } now = s'' :=
          ok_inj (by simpa only [TcpLayerStepClock.step_clock_eq, bind_ok,
            Aeneas.Std.uncurry_apply_pair] using taken)
        exact lt_of_lt_of_le (too_large_lowered_retry_burst_lt laws.rows
          ⟨n, counted, index, entry⟩ mutRead limited ready.live lower stepped) bound
      · -- The send MSS is kept, so `limit_segment` wrote only the path MSS
        -- (`limit_segment_kept`, the SMSS being at most the send MSS): the refusal is
        -- `unsent_chosen` on the row with that path MSS, which is as ready as before.
        simp only [lower, ↓reduceIte] at taken
        obtain ⟨_, _, rows', _⟩ := nextRel.witness
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          _, _, _, _, matched, _⟩ := (rows'.slot_wf at_ row ⟨n, counted, index, entry⟩).connected ready.live
        obtain ⟨pathMss, rfl⟩ := TcpEffect.limit_segment_kept limited lower
          (matched.smss_le_send_mss ready.live)
        obtain ⟨newCount, newRead⟩ := laws.rows.2.1 s'.rows at_ row back mutRead
          { row with incarnation.send_cold.path_mss := pathMss }
        let limitedHost : Tcp M Bf Rn Rw Ow :=
          { s' with rows := back (some { row with incarnation.send_cold.path_mss := pathMss }) }
        have count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count limitedHost.rows =
            ok n := newCount.trans counted
        have written : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row limitedHost.rows at_ =
            ok (some { row with incarnation.send_cold.path_mss := pathMss }) := by
          show mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some _)) at_ = _
          rw [newRead at_]; simp
        have others : ∀ j, j ≠ at_ →
            mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row limitedHost.rows j =
              mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j := by
          intro j other
          show mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some _)) j = _
          rw [newRead j]; simp [other]
        have kept : retryBurst mem limitedHost ≤ retryBurst mem s' := by
          apply retryBurst_le mem
          · exact burst_le_of_row_update mem (s' := limitedHost) rfl (le_refl _) (le_refl _) counted
              count index entry written others (Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, le_refl _⟩⟩⟩)
          · have sum := mssBudget_update mem (s' := limitedHost) counted count index entry written others
            have same : rowMssBudget { row with incarnation.send_cold.path_mss := pathMss } =
                rowMssBudget row := rfl
            omega
          · have sum := sumRows_update mem s'.rows limitedHost.rows
              (fun row => TcpLayerFlight.flightRetryWork row.flight) n at_ row
              { row with incarnation.send_cold.path_mss := pathMss } counted count index entry written
              others
            show sumRows mem limitedHost.rows _ ≤ sumRows mem s'.rows _
            dsimp only at sum
            omega
        have refusedRow := refused_prepared_row laws.rows (s := limitedHost) (i := at_)
          (old := { row with incarnation.send_cold.path_mss := pathMss }) selected
          ⟨n, count, index, written⟩ (ready.path_mss pathMss)
          (fun _ sent => TcpLayerTopTimersRowEmit.prepared_sent_post_of_run_path_mss now hd hRel
            hprep nextRel selected ⟨n, counted, index, entry⟩
            (rows'.slot_wf at_ row ⟨n, counted, index, entry⟩).planning.bounds pathMss sent)
          taken
        exact lt_of_lt_of_le (lt_of_lt_of_le refusedRow.1 kept) bound
    have hunsent := run (fun limit e => large ⟨limit, e⟩)
    exact lt_of_lt_of_le (refused_prepared_row laws.rows selected present ready
      (fun _ sent => TcpLayerTopTimersRowEmit.prepared_sent_post_of_run now hd hRel hprep nextRel
        selected present (by obtain ⟨_, _, rows', _⟩ := nextRel.witness; exact (rows'.slot_wf at_ row present).planning.bounds) sent) hunsent).1 bound

#print axioms prepare_emit_burst_lt
#print axioms prepare_unsent_burst_lt

end TcpLayerTopTimersBurstHost
