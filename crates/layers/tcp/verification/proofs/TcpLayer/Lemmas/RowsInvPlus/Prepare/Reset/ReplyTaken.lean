import TcpLayer.Effect.Tcp.TakeOwed
import TcpLayer.Lemmas.ClockFrame
import TcpLayer.Lemmas.Queue.ChosenEntry
import TcpLayer.Lemmas.Queue.ReplySteps
import TcpLayer.Lemmas.Recoverable.OnTime.OnTimeOfRelSameHost
import TcpLayer.Lemmas.RowsInvPlus.Host.Common
import TcpLayer.Lemmas.Timers.Reset.PopOwedRelCore
import TcpLayer.Inv.OrphansShut

/-! # The host after the chosen owed reply left its queue

The reply is sent, refused below, or dropped at the clock's ceiling. Each is
one step of the log, and each leaves the host the same. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus
open TcpLayerStepClock (effNow stepped stepped_eq clock_le_effNow effNow_lt_far)

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlusPrepare

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h h' : List LayerEv}

/-- `take_owed` after the clock was read. -/
theorem take_chosen (now : U64) (ring : OwedRing (owedLaw laws) s) {reply : Owed}
    (chosen : ChosenReply (owedLaw laws) s reply) :
    ∃ owed start len, Tcp.take_owed mem (stepped s now) =
        ok (reply, { s with clock := effNow s now, owed := owed, owed_start := start,
                            owed_len := len }) ∧
      TcpEffect.OwedTaken (owedLaw laws) s owed start len := by
  obtain ⟨owed, start, len, run, taken⟩ := TcpEffect.Tcp.take_owed_spec
    (s := { s with clock := effNow s now }) ⟨ring.start_lt, ring.len_le⟩
    chosen.below chosen.read
  exact ⟨owed, start, len, stepped_eq s now ▸ run,
    ⟨taken.size, taken.start_lt, taken.fewer, taken.others⟩⟩

/-- The queue's invariant after the step `ev` took `entry` out. -/
private theorem host_queue_taken {t : U64} (inv : HostQueueInv mem laws s l) {owed : Ow}
    {start len : Usize} (taken : TcpEffect.OwedTaken (owedLaw laws) s owed start len)
    (below : (TcpEffect.chosenOwed s).val < s.owed_len.val) {ost : OwedState}
    (owes : owedState l = some ost) {ev : CallsEv Msg}
    (owes' : owedState (l ++ [ev]) =
      some { ost with replies := ost.replies.eraseIdx (TcpEffect.chosenOwed s).val })
    (reports : pendingReports (l ++ [ev]) = pendingReports l) :
    HostQueueInv mem laws { s with clock := t, owed := owed, owed_start := start, owed_len := len,
                                   prepared := .Nothing } (l ++ [ev]) :=
  { inv with
    owed_match := by
      obtain ⟨_, same, size, items, aborts⟩ := inv.owed_match
      obtain rfl := Option.some.inj (owes.symm.trans same)
      refine ⟨_, owes', ?_, fun k (lt : k < len.val) => ?_, aborts⟩
      · have := taken.fewer
        rw [List.length_eraseIdx_of_lt (by omega)]
        dsimp only
        omega
      · have := taken.fewer
        obtain ⟨item, entry, read, at_, matched⟩ :=
          items (if k < (TcpEffect.chosenOwed s).val then k else k + 1) (by split <;> omega)
        refine ⟨item, entry, (taken.others k lt).trans read, ?_, matched⟩
        rw [List.getElem?_eraseIdx]
        split at at_ <;> rename_i side <;> simpa only [side, ↓reduceIte] using at_
    deferred_row_logged := fun i row slot live put =>
      List.mem_append_left _ (inv.deferred_row_logged i row slot live put)
    deferred_owed_imp := fun set_ => by
      have := TcpEffect.chosenOwed_pos (s := s) set_
      have := taken.fewer
      exact ⟨by dsimp only; omega, (inv.deferred_owed_imp set_).2⟩
    pending_reports_match := by rw [reports]; exact inv.pending_reports_match }

/-- The chosen reply left the queue at the host's clock, by the step `ev`. -/
theorem reply_taken (now : U64) (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    {owed : Ow} {start len : Usize} (taken : TcpEffect.OwedTaken (owedLaw laws) s owed start len)
    (below : (TcpEffect.chosenOwed s).val < s.owed_len.val) {ost : OwedState}
    (owes : owedState l = some ost) {entry : QueuedReply}
    (first : takeOldestTo entry.way ost.replies =
      some (entry, ost.replies.eraseIdx (TcpEffect.chosenOwed s).val)) {ev : CallsEv Msg}
    (same : owedStep ost ev = owedStep ost (replySent (effNow s now).val entry))
    (time : ev.time = some (effNow s now).val) (silent : toHostLog [ev] = [])
    (reports : ∀ prs, reportsStep prs ev = some prs) (waits : ∀ t nm, ev ≠ .deferred t nm)
    (quiet : ev.callQuiet = true) (sized : ev.sizeQuiet = true)
    (kept : (∃ ost', owedState (l ++ [ev]) = some ost') →
      (∃ prs, pendingReports (l ++ [ev]) = some prs) → NonDecreasing (l ++ [ev]) →
      Kept (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) tcpReading
        (l ++ [ev]) h') :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    TcpTopInvPlus mem laws config key cookieKey deviceMtu
        { s with clock := effNow s now, owed := owed, owed_start := start, owed_len := len,
                 prepared := .Nothing } (l ++ [ev]) h' ∧
      r.At (r.clock l now) [ev] ∧ OnTime r l [ev] (r.clock l now) (r.clock l now) ∧
      owedState (l ++ [ev]) = some { ost with replies := ost.replies.eraseIdx (TcpEffect.chosenOwed s).val } := by
  intro r
  have inv := H.clock_inv
  have later := clock_le_effNow s now
  have log : toHostLog (l ++ [ev]) = toHostLog l := by
    rw [toHostLog_append, silent, List.append_nil]
  have ordered : NonDecreasing (l ++ [ev]) :=
    TcpLayerTopTimersReset.nonDecreasing_append_singleton inv.non_decreasing
      (fun e among t at_ =>
        (TcpLayerTopTimersReset.calls_time_le_clock inv e among t at_).trans later) time
  have owes' : owedState (l ++ [ev]) =
      some { ost with replies := ost.replies.eraseIdx (TcpEffect.chosenOwed s).val } := by
    unfold owedState at owes ⊢
    rw [owedFrom_append, owes]
    simp only [Option.bind_some, owedFrom, same, owedStep_replySent first]
  have reports' : pendingReports (l ++ [ev]) = pendingReports l := by
    unfold pendingReports
    rw [pendingReportsFrom_append]
    cases pendingReportsFrom [] l with
    | none => rfl
    | some prs => simp only [Option.bind_some, pendingReportsFrom, reports prs]
  have queue := host_queue_taken (t := effNow s now) H.host_queue taken below owes owes' reports'
  have clock : ClockInv mem laws config key cookieKey deviceMtu
      { s with clock := effNow s now, owed := owed, owed_start := start, owed_len := len,
               prepared := .Nothing } (l ++ [ev]) := by
    refine inv.frame [.log, .clock, .owed, .owedLen, .owedStart] ?_ ?_
    · clock_same
      case resets => exact fun before => before.append (.of_unrecorded silent)
    · clock_rest
      case non_decreasing => exact ordered
      case clock_eq =>
        rw [TcpLayerTopTimersReset.latest_append,
          TcpLayerTopTimersReset.latest_singleton _ _ _ time, ← inv.clock_eq]
        exact (Nat.max_eq_right later).symm
      case host_time_le =>
        exact fun e among t at_ => (inv.host_time_le e (log ▸ among) t at_).trans later
      case owed_cap_pos => exact Nat.zero_lt_of_lt taken.start_lt
      case owed_cap_ok => exact (Nat.le_of_eq taken.size).trans inv.owed_cap_ok
      case owed_room => exact inv.owed_room.trans (Nat.le_of_eq taken.size.symm)
      case owed_len_le =>
        have := taken.fewer
        exact (show len.val ≤ s.owed_len.val by omega).trans
          (inv.owed_len_le.trans (Nat.le_of_eq taken.size.symm))
      case owed_start_lt => exact taken.start_lt
      case clock_lt_far => exact effNow_lt_far s now inv.clock_lt_far
  obtain ⟨_, pending, -⟩ := H.host_queue.pending_reports_match
  have log' := kept ⟨_, owes'⟩ ⟨_, reports'.trans pending⟩ ordered
  obtain ⟨cs, before⟩ := H.witness
  have after := TcpLayerTopRowsInvPlusHost.rowsWitnessAt_of_same_rows_same_hostLog
    (s' := { s with clock := effNow s now, owed := owed, owed_start := start, owed_len := len,
                    prepared := .Nothing }) (l' := l ++ [ev]) before rfl (fun _ _ => Iff.rfl) log later
    (fun _ _ => List.mem_append_left _)
    (TcpLayerTopTimersReset.recoverable_back_of_equiv_own
      (ev' := replySent (effNow s now).val entry) (by cases entry <;> exact ⟨rfl, rfl⟩) time
      (by cases entry <;> rfl) (inv.clock_eq ▸ later) (by rw [silent]; cases entry <;> rfl)
      (fun st at_ => by obtain rfl := Option.some.inj (owes.symm.trans at_); exact same.symm)
      (fun prs => by rw [reports]; cases entry <;> rfl)
      (fun t nm => ⟨waits t nm, by cases entry <;> exact nofun⟩))
    (before.2.1.1.timers_kept.append (quiet_keeps_none (List.forall_mem_singleton.mpr sized)))
  have now_ := TcpLayerTopTimersReset.effNow_eq_clock now inv
  refine ⟨⟨log', clock, queue, ⟨cs, after⟩, log.symm ▸ H.only_logged, log.symm ▸ H.opened⟩, ?_, ?_, owes'⟩
  · intro e among t at_
    obtain rfl := List.mem_singleton.mp among
    exact now_ ▸ (Option.some.inj (time.symm.trans at_)).symm
  · rw [← now_]
    exact TcpLayerTopRecoverable.onTime_of_rel_same_host inv clock queue before.1
      after.2.1.1 log later le_rfl log'.allowed.2.2.2.2.1
      (fun _ among => by rwa [List.mem_singleton.mp among])
      (fun _ among => by rwa [List.mem_singleton.mp among])

end TcpLayerTopRowsInvPlusPrepare
