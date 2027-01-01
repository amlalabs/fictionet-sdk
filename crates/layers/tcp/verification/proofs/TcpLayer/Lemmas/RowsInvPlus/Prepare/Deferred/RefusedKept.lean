import TcpLayer.Lemmas.Recoverable.OnTime.OnTimeOfRelSameHost
import TcpLayer.Lemmas.Row.Path.SizeRefusal.LimitSnoc
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Lost.Order.Queue
import TcpLayer.Lemmas.RowsInvPlus.Prepare.StepClock.ClearDeferredKeepsWithReads
import TcpLayer.Lemmas.Timers.Reset.PopOwedRelCore
import TcpLayer.Lemmas.Timers.Tick.Shared.EvTimeLeOfRecReads

/-! # The log takes a refused segment that is kept

The segment was put off, so nothing changes in the host and no connection's log grows: the refusal is told to the
layer above alone (`CallsEv.unsentSeg … false`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopRowsInvPlus
open TcpLayerTopTimersReset (kept_append_down_unsent nonDecreasing_append_singleton calls_time_le_clock
  recoverable_back_of_equiv_own)

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlusPrepare

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
variable {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}

theorem refused_kept (kept : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    {asked : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading} {why : Nr} {nm : Nat} {pair : Pair Address} {tx : Tx}
    {more : SendMore} {told : Down} (now_ : tx.t = s.clock.val)
    (reads : tcpReading.down (.request asked) told)
    (tells : (CallsEv.unsentSeg nm pair tx more (tcpRefusalOf why) false : CallsEv Msg).down = [told])
    (sized : ∀ cs, HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs
        (tcpCookieTags cookieKey) →
      sizeRefusalOk (tcpNamedConfigOf config.receive_bytes deviceMtu key) cs (toHostLog l)
        (.unsentSeg nm pair tx more (tcpRefusalOf why) false))
    (runs : ∀ cs, HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs
        (tcpCookieTags cookieKey) → RowsInvPlus mem laws config key cookieKey deviceMtu s cs l →
      nm ∈ names (toHostLog l) ∧ (tx.seg.segLen = 0 ∨ timerRuns cs (toHostLog l) nm = true)) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    let ev : CallsEv Msg := .unsentSeg nm pair tx more (tcpRefusalOf why) false
    TcpTopInvPlus mem laws config key cookieKey deviceMtu s (l ++ [ev])
        (h ++ [.down (.request asked), .unsent why]) ∧
      r.At s.clock.val [ev] ∧ OnTime r l [ev] s.clock.val s.clock.val := by
  intro r ev
  have clock := kept.clock_inv
  obtain ⟨cs, hostReads, ⟨rows, records⟩, notBefore, due⟩ := kept.witness
  have timers : TimerRunsWhileKept cs (l ++ [ev]) :=
    let ⟨named, timer⟩ := runs cs hostReads ⟨rows, records⟩
    rows.timers_kept.put_off named timer
  have time : ev.time = some s.clock.val := congrArg some now_
  have times : ∀ e ∈ [ev], r.time e = some s.clock.val := fun _ member => List.mem_singleton.mp member ▸ time
  have host : toHostLog (l ++ [ev]) = toHostLog l := by simp [toHostLog_append, toHostLog, ev]
  have ordered : NonDecreasing (l ++ [ev]) :=
    nonDecreasing_append_singleton clock.non_decreasing (calls_time_le_clock clock) time
  have owed : owedState (l ++ [ev]) = owedState l := by
    unfold owedState; rw [owedFrom_append]; cases owedFrom OwedState.empty l <;> rfl
  have reports : pendingReports (l ++ [ev]) = pendingReports l := by
    unfold pendingReports; rw [pendingReportsFrom_append]
    cases pendingReportsFrom [] l <;> cases why <;> rfl
  have calls : Kept r tcpReading (l ++ [ev]) (h ++ [.down (.request asked), .unsent why]) :=
    kept_append_down_unsent kept.kept rfl rfl rfl rfl tells reads (owed ▸ kept.kept.allowed.2.1)
      (reports ▸ kept.kept.allowed.2.2.1) ordered
      ⟨cs, host ▸ hostReads, timers⟩ sized
  have clock' : ClockInv mem laws config key cookieKey deviceMtu s (l ++ [ev]) := by
    refine clock.frame [.log] ?_ ?_
    · clock_same
    · clock_rest
      case non_decreasing => exact ordered
      case clock_eq =>
        exact (TcpLayerTopTimersTickShared.latest_append_const r clock.clock_eq.symm times).symm
      case host_time_le => rw [host]; exact clock.host_time_le
  have queue' : HostQueueInv mem laws s (l ++ [ev]) :=
    TcpLayerSizeRefusal.HostQueueInv.of_log kept.host_queue owed reports fun _ _ => List.mem_append_left _
  have back := recoverable_back_of_equiv_own (l := l) (ev := ev) (ev' := .clockTick s.clock.val) (by trivial) time
    rfl clock.clock_eq.ge rfl (fun _ _ => rfl) (fun _ => by cases why <;> rfl) fun _ _ => ⟨nofun, nofun⟩
  have step := recordsStep_same_host_same_rows (s' := s) hostReads rows notBefore due rfl (Nat.le_refl _) rfl host back (kept := timers)
  have after : TcpTopInvPlus mem laws config key cookieKey deviceMtu s (l ++ [ev])
      (h ++ [.down (.request asked), .unsent why]) := by
    have ⟨cs', reads', rows', notBefore', due', _⟩ := step
    exact .of_step ⟨calls, clock', queue', ⟨cs', reads', rows', notBefore', due'⟩, host ▸ kept.only_logged,
      host ▸ kept.opened⟩ step records
  exact ⟨after, TcpLayerTopTimersTickShared.at_of_time_list _ times,
    TcpLayerTopRecoverable.recoverable_of_rel_same_host clock clock' queue' hostReads
      (rowsInv_same_host_same_rows rows rfl host back (kept := timers)) host (Nat.le_refl _) (Nat.le_refl _)
      calls.allowed.2.2.2.2.1 fun _ => calls.allowed.2.2.2.2.2.2⟩

end TcpLayerTopRowsInvPlusPrepare
