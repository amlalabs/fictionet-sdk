import StackProofs.Top.Glue.PollPublicPollJoinSocketsSweep
import TcpLayer.Top.Calls.HeldTextWaits
import TcpLayer.Top.Join.TimersRun
import TcpLayer.Top.Wake.HeldText
import TcpLayer.Top.Wake.TextRunTimers

/-! # The two calls on TCP when the device is full

The text TCP holds back starts to wait, and TCP's timers run. Neither call hands TCP anything and TCP answers nothing:
its log goes on at the clock of the stack, and the history stays. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- A step of TCP alone, at the clock of the stack. -/
theorem PublicPollAt.tcpAlone {before : p.State} {m : PublicModel p} (at_ : PublicPollAt p before m)
    (synced : PublicSynced p before m) {next : p.TcpTable} {es : List TcpLayerTopJoin.TcpSettleEv}
    (after : TcpTop.TcpRel p.tcp.fictionet_layer_tcpmemoryMemoryInst p.storage.tcpLayer m.base.tcpCfg m.base.tcpKey
      m.base.cookieKey m.base.mtu next.host (m.tcpLog ++ es) m.tcpEvents)
    (stamped : Stamped m.tcpRules m.tcpLog before.ifaceState.stack.last_now (m.tcpLog ++ es))
    (dials : TcpTop.DialsStand p.tcp.fictionet_layer_tcpmemoryMemoryInst p.storage.tcpLayer m.base.tcpCfg m.base.tcpKey
      m.base.cookieKey m.base.mtu next.host m.tcpLog m.tcpEvents)
    (stood : TcpTop.TextStood p.tcp.fictionet_layer_tcpmemoryMemoryInst p.storage.tcpLayer m.base.tcpCfg m.base.tcpKey
      m.base.cookieKey m.base.mtu before.sockets.tcp.host m.tcpLog next.host m.tcpLog)
    (listeners : TcpTop.ListenersStand p.tcp.fictionet_layer_tcpmemoryMemoryInst m.base.tcpCfg m.base.tcpKey m.base.cookieKey
      m.base.mtu before.sockets.tcp.host m.tcpLog next.host m.tcpLog m.tcpEvents)
    (marks : SocketsMarked before.sockets → SocketsMarked (before.withTcp next).sockets)
    (entries : next.entries = before.sockets.tcp.entries := by rfl) :
    PublicPollRan p before (before.withTcp next) m (PublicNoDevice before (before.withTcp next))
      fun last => PublicSynced p (before.withTcp next) last ∧ PublicBookStill m last := by
  obtain ⟨_, _, top, _⟩ := id after
  have mtu := top.clock_inv.device_mtu_eq
  have kept := (at_.tcpLive synced).passes (steps := es) (items := []) (by rwa [List.append_nil])
    (dials.quiet (by simp [NoneDown])) (List.forall_mem_nil _)
  exact (at_.tcpStep mtu (List.forall_mem_nil _) (List.forall_mem_nil _) kept stamped
    (fun told => marks (told.resolve_right (by simp))) (.of_entries entries)
    (.since mtu (by rw [synced.tcp_at_mtu]; exact stood.later _)
      (by
        rw [synced.tcp_at_mtu]
        exact listeners.grows (xs := []) (by rwa [List.append_nil]) (by simp [NoneHeard])
          (by simp [NoneDown]))) listeners.micros).weaken (fun _ h => h)
    fun _ base _ h => ⟨by unfold PublicSynced; rw [base]; exact mtu, h.2.1.toPublicBookStill⟩

theorem public_text_waits_law (p : PublicProfile) : PublicTextWaitsLaw p := by
  intro before host run m at_ synced
  obtain ⟨_, _, ran, -, after, timed, onTime⟩ :=
    TcpTop.held_text_waits_step (at_.tcpLive synced).1 before.ifaceState.stack.last_now
  obtain rfl := Library.ok_inj (run.symm.trans ran)
  exact at_.tcpAlone synced after ((Stamped.refl _ _).grow timed onTime)
    ((at_.tcpLive synced).2.2.2.of_held_text_waits (at_.tcpLive synced).1 run)
    (.of_call (fun rel' timed => timed.of_held_text_waits run rel') fun _ _ from_ =>
      from_.of_held_text_waits p.storage.tcpLayer run)
    ((TcpTop.ListenersStand.refl (at_.tcpLive synced).1.1).kept (.of_numbers
      (.of_held_text_waits p.storage.tcpLayer (Nat.zero_le _) run)
        (TcpLayerTopJoin.RunsKept.of_held_text_waits p.storage.tcpLayer run).holders)) id

theorem public_run_timers_law (p : PublicProfile) : PublicRunTimersLaw p := by
  intro before host run m at_ synced
  have live := (at_.tcpLive synced).1
  obtain ⟨_, _, ran, after, timed, onTime, -⟩ :=
    TcpLayerTopJoin.run_timers_keeps_settle before.ifaceState.stack.last_now live
  obtain rfl := Library.ok_inj (run.symm.trans ran)
  exact at_.tcpAlone synced after ((Stamped.refl _ _).grow timed onTime)
    ((at_.tcpLive synced).2.2.2.of_run_timers live run)
    (.of_call (fun rel' timed => timed.of_run_timers live run rel') fun rel' waited from_ =>
      from_.of_run_timers live run rel' waited)
    ((TcpTop.ListenersStand.refl live.1).kept
      (.of_numbers (.of_run_timers p.storage.tcpLayer (TcpTop.rows_counted live) (Nat.zero_le _) run)
      (TcpLayerTopJoin.RowsKept.of_run_timers p.storage.tcpLayer run).fronts.holders)) (Or.imp_right (.imp_left fun _ => rfl))

end StackGlue.Poll
