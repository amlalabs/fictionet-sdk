import StackProofs.Effect.Sockets.ReportsTaken
import StackProofs.Top.Glue.PollEndWakeTcp
import StackProofs.Top.Glue.PollTcpHostRanRelated

/-! # TCP through the sweep after the loop

`finish_egress_poll` pulls the reports of TCP at the time of its table and clears the places that are over
(`finish_egress_poll_keeps`). `sweep_tcp_rests`: a TCP at rest stays so. `TcpAtRest.wake_later`: then its wake
is past the clock. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpTop (RestsAt TcpRel)

set_option autoImplicit false

namespace StackGlue.Poll

section table

variable {TM TE UM UE B G C O U P Rows Addr : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {udp : sockets.UdpMemory UM UE U P Rows Addr} {s b : sockets.tcp.TcpSockets TM TE B G C O}
  {I : fictionet_layer_tcp.Tcp TM B G C O → Prop}

local notation "Mem" => tcp.fictionet_layer_tcpmemoryMemoryInst

private theorem swept_keeps {rows i : Usize}
    (settle : ∀ {a next at_ did}, I a → fictionet_layer_tcp.Tcp.settle Mem a at_ = ok (did, next) → I next)
    (swept : StackEffect.Swept tcp rows i s b) (held : I s.host) :
    I b.host ∧ b.due_at = s.due_at ∧ b.now = s.now := by
  induction swept with
  | over => exact ⟨held, rfl, rfl⟩
  | stays _ _ _ _ ih => exact ih held
  | owes _ _ _ run _ ih | frees _ _ _ run _ _ ih => exact ih (settle held run)

/-- **The sweep** keeps what a pull at the time of the table and a clearing keep, and the times of the table. -/
theorem finish_egress_poll_keeps {ss after : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {swept : Bool}
    (pull : ∀ {a next up}, I a → TcpTop.pull Mem a ss.tcp.now = ok (up, next) → I next)
    (settle : ∀ {a next at_ did}, I a → fictionet_layer_tcp.Tcp.settle Mem a at_ = ok (did, next) → I next)
    (run : sockets.upper.SocketSet.finish_egress_poll tcp udp ss = ok (swept, after)) (held : I ss.tcp.host) :
    I after.tcp.host ∧ after.tcp.due_at = ss.tcp.due_at ∧ after.tcp.now = ss.tcp.now := by
  unfold sockets.upper.SocketSet.finish_egress_poll at run
  split at run
  · obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    split at run
    · obtain ⟨⟨_, table⟩, settled, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
      obtain ⟨last, _, sweep, _, marked⟩ := StackEffect.tcpSockets_settle_pending_iff.mp settled
      obtain ⟨mid, _, pulls, _, walk⟩ := StackEffect.tcpSockets_sweep_leaving_iff.mp sweep
      obtain ⟨held, due, now⟩ := StackEffect.reports_taken_keep pull (StackEffect.tcpSockets_pull_reports_taken pulls) held
      obtain ⟨held, due', now'⟩ := swept_keeps settle walk held
      obtain ⟨_, rfl⟩ : ∃ pending, table = { last with pending } := by
        rcases marked with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact ⟨_, rfl⟩
      exact ⟨held, due'.trans due, now'.trans now.1⟩
    · obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
      exact ⟨held, rfl, rfl⟩
  · obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
    exact ⟨held, rfl, rfl⟩

end table

variable {p : PublicProfile}

/-- **The sweep after the loop leaves TCP at rest.** -/
theorem sweep_tcp_rests {before : p.State} {m : PublicModel p} {swept : Bool} {next : p.Sockets} {clock : U64}
    (at_ : PublicPollAt p before m) (synced : PublicSynced p before m) (rests : TcpAtRest p before.sockets.tcp clock)
    (run : sockets.upper.SocketSet.finish_egress_poll p.tcp p.udp before.sockets = ok (swept, next)) :
    TcpAtRest p next.tcp clock := by
  obtain ⟨time, t, later, rests⟩ := rests
  have ran {a b question answer} {now : U64} {opens : Usize → Prop} (call : TcpHostRan p.tcp.fictionet_layer_tcpmemoryMemoryInst
      p.storage.tcpLayer m.base.mtu opens true now a [(question, answer)] b)
      (rel : ∃ log events, TcpRel p.tcp.fictionet_layer_tcpmemoryMemoryInst p.storage.tcpLayer m.base.tcpCfg
        m.base.tcpKey m.base.cookieKey m.base.mtu a log events) :
      ∃ log events, TcpRel p.tcp.fictionet_layer_tcpmemoryMemoryInst p.storage.tcpLayer m.base.tcpCfg
        m.base.tcpKey m.base.cookieKey m.base.mtu b log events :=
    let ⟨_, _, rel⟩ := rel
    ⟨_, _, (call.related rel).choose_spec⟩
  obtain ⟨⟨rests, _⟩, _, same⟩ := finish_egress_poll_keeps
    (I := fun host => RestsAt p.tcp.fictionet_layer_tcpmemoryMemoryInst host t ∧
      ∃ log events, TcpRel p.tcp.fictionet_layer_tcpmemoryMemoryInst p.storage.tcpLayer m.base.tcpCfg m.base.tcpKey
        m.base.cookieKey m.base.mtu host log events)
    (fun {_ _ up} ⟨rests, rel⟩ pull => ⟨rests.pull p.storage.tcpLayer (time ▸ later) pull,
      ran (opens := fun _ => False) (.call (now := before.sockets.tcp.now) (question := .inr (.inr ())) (answer := .inr (.inr up)) trivial trivial
        (by simp only [_root_.TcpTop.pull] at pull; simp only [pull, Std.bind_ok, Std.uncurry_apply_pair]) (.nil _)) rel⟩)
    (fun {_ _ at_ did} ⟨rests, rel⟩ settle => ⟨rests.settle rel.choose_spec.choose_spec settle,
      ran (opens := (· = at_)) (.call (now := 0#u64) (question := .inr (.inl at_)) (answer := .inr (.inl did))
        trivial rfl
        (by simp only [settle, Std.bind_ok, Std.uncurry_apply_pair]) (.nil _))
        rel⟩)
    run ⟨rests, _, _, at_.tcp_rel synced⟩
  exact ⟨same.trans time, t, later, rests⟩

/-- A TCP at rest at the clock of the stack wakes after it. -/
theorem TcpAtRest.wake_later {state : p.State} {m : PublicModel p} (at_ : PublicPollAt p state m)
    (synced : PublicSynced p state m) (rests : TcpAtRest p state.sockets.tcp state.ifaceState.stack.last_now)
    {wake : U64} (read : tcpHostWake p.tcp state.sockets = ok wake) :
    state.ifaceState.stack.last_now.val < wake.val := by
  obtain ⟨_, _, later, rests⟩ := rests
  exact rests.wake_later (at_.tcp_rel synced) later (by have := at_.clock_early; omega) read

end StackGlue.Poll
