import StackProofs.Effect.Sockets.FinishEgressPoll
import StackProofs.Lemmas.TcpSettleAsked
import StackProofs.Effect.Sockets.PullTransports
import StackProofs.Effect.Sockets.EndEgressPoll
import StackProofs.Effect.Sockets.ReportsTaken
import StackProofs.Top.Glue.PollEndWakeTcp
import StackProofs.Top.Glue.PollTcpHostRanRelated

/-! # TCP through the sweep after the loop

`finish_egress_poll` pulls the reports of TCP at the time of its table and clears the places that are over
(`finish_egress_poll_keeps`). A poll that sends hands up TCP's reports first (`end_egress_poll_keeps`, `sweep_tcp_keeps`). `sweep_tcp_rests`: a TCP at rest stays so. `TcpAtRest.wake_later`: then its wake
is past the clock. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpTop (RestsAt TcpRel)

open TcpLayerTopJoin (SettleSized settleWith)
open StackEffect.StorageSliceVec (TcpMemoryLaws)

set_option autoImplicit false

namespace StackGlue.Poll

section table

variable {TM TE UM UE B G C O U P Rows Addr : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {udp : sockets.UdpMemory UM UE U P Rows Addr} {s b : sockets.tcp.TcpSockets TM TE B G C O}
  {I : fictionet_layer_tcp.Tcp TM B G C O → Prop}

local notation "Mem" => tcp.fictionet_layer_tcpmemoryMemoryInst

private theorem swept_keeps (memory : TcpMemoryLaws tcp) {rows i : Usize}
    (settle : ∀ {a next at_ did memoryOf sizes}, I a → SettleSized Mem memoryOf sizes →
      settleWith Mem memoryOf a at_ sizes = ok (did, next) → I next)
    (swept : StackEffect.Swept tcp rows i s b) (held : I s.host) :
    I b.host ∧ b.due_at = s.due_at ∧ b.now = s.now := by
  induction swept with
  | over => exact ⟨held, rfl, rfl⟩
  | stays _ _ _ _ ih => exact ih held
  | owes _ _ _ run _ ih | frees _ _ _ run _ _ ih =>
    obtain ⟨_, _, _, sized, run⟩ := run.asked memory
    exact ih (settle held sized run)

/-- **The sweep** keeps what a pull at the time of the table and a clearing keep, and the times of the table. -/
theorem finish_egress_poll_keeps (memory : TcpMemoryLaws tcp)
    {ss after : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {swept : Bool}
    (pull : ∀ {a next up}, I a → TcpTop.pull Mem a ss.tcp.now = ok (up, next) → I next)
    (settle : ∀ {a next at_ did memoryOf sizes}, I a → SettleSized Mem memoryOf sizes →
      settleWith Mem memoryOf a at_ sizes = ok (did, next) → I next)
    (run : sockets.upper.SocketSet.finish_egress_poll tcp udp ss = ok (swept, after)) (held : I ss.tcp.host) :
    I after.tcp.host ∧ after.tcp.due_at = ss.tcp.due_at ∧ after.tcp.now = ss.tcp.now := by
  replace run := StackEffect.socketSet_finish_egress_poll_ran run
  obtain ⟨_, _, run, -, -, rfl⟩ := run
  unfold sockets.upper.SocketSet.finish_tcp_poll at run
  split at run
  · obtain ⟨⟨_, _, _⟩, _, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    split at run
    · obtain ⟨⟨_, table⟩, settled, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
      obtain ⟨last, _, sweep, _, marked⟩ := StackEffect.tcpSockets_settle_pending_iff.mp settled
      obtain ⟨mid, _, pulls, _, walk⟩ := StackEffect.tcpSockets_sweep_leaving_iff.mp sweep
      obtain ⟨held, due, now⟩ := StackEffect.reports_taken_keep pull (StackEffect.tcpSockets_pull_reports_taken pulls) held
      obtain ⟨held, due', now'⟩ := swept_keeps memory settle walk held
      obtain ⟨_, rfl⟩ : ∃ pending, table = { last with pending } := by
        rcases marked with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact ⟨_, rfl⟩
      exact ⟨held, due'.trans due, now'.trans now.1⟩
    · obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
      exact ⟨held, rfl, rfl⟩
  · obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
    exact ⟨held, rfl, rfl⟩

/-- **The end of a poll that sends** keeps what a pull at its time or at the time of the table and a clearing keep, and
the times of the table. -/
theorem end_egress_poll_keeps (memory : TcpMemoryLaws tcp)
    {ss after : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {swept : Bool} {now : U64}
    (pull : ∀ {a next up time}, time = now ∨ time = ss.tcp.now → I a → TcpTop.pull Mem a time = ok (up, next) → I next)
    (settle : ∀ {a next at_ did memoryOf sizes}, I a → SettleSized Mem memoryOf sizes →
      settleWith Mem memoryOf a at_ sizes = ok (did, next) → I next)
    (run : sockets.upper.SocketSet.end_egress_poll tcp udp ss now = ok (swept, after)) (held : I ss.tcp.host) :
    I after.tcp.host ∧ after.tcp.due_at = ss.tcp.due_at ∧ after.tcp.now = ss.tcp.now := by
  obtain ⟨_, ⟨held, due, now_⟩, sweep⟩ := StackEffect.socketSet_end_egress_poll_keeps run
    (I := fun mid => I mid.tcp.host ∧ mid.tcp.due_at = ss.tcp.due_at ∧ mid.tcp.now = ss.tcp.now) ⟨held, rfl, rfl⟩
    fun tell => by
      obtain ⟨_, _, reports, rfl⟩ := StackEffect.socketSet_pull_tcp_iff.mp tell
      obtain ⟨held, due, marks⟩ := StackEffect.reports_taken_keep (pull (.inl rfl))
        (StackEffect.tcpSockets_pull_reports_taken reports) held
      exact ⟨held, due, marks.1⟩
  obtain ⟨held, due', now'⟩ := finish_egress_poll_keeps memory (pull (.inr now_)) settle sweep held
  exact ⟨held, due'.trans due, now'.trans now_⟩

end table

variable {p : PublicProfile}

/-- **The end of a poll that sends** keeps what a pull and a clearing keep of a host in TCP's relation, and the time of
the table. -/
theorem sweep_tcp_keeps {before : p.State} {m : PublicModel p} {swept : Bool} {next : p.Sockets}
    {I : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O → Prop} (at_ : PublicPollAt p before m) (synced : PublicSynced p before m)
    (pull : ∀ {a b up log events}, TcpRel p.tcp.fictionet_layer_tcpmemoryMemoryInst p.storage.tcpLayer m.base.tcpCfg
      m.base.tcpKey m.base.cookieKey m.base.mtu a log events → I a →
      TcpTop.pull p.tcp.fictionet_layer_tcpmemoryMemoryInst a before.sockets.tcp.now = ok (up, b) → I b)
    (settle : ∀ {a b at_ did memoryOf sizes log events}, TcpRel p.tcp.fictionet_layer_tcpmemoryMemoryInst p.storage.tcpLayer m.base.tcpCfg
      m.base.tcpKey m.base.cookieKey m.base.mtu a log events → I a →
      settleWith p.tcp.fictionet_layer_tcpmemoryMemoryInst memoryOf a at_ sizes = ok (did, b) → I b)
    (run : sockets.upper.SocketSet.end_egress_poll p.tcp p.udp before.sockets before.ifaceState.stack.last_now =
      ok (swept, next))
    (clocked : before.sockets.tcp.now = before.ifaceState.stack.last_now)
    (held : I before.sockets.tcp.host) : I next.tcp.host ∧ next.tcp.now = before.sockets.tcp.now := by
  have ran {a b question answer} {now : U64} {opens : Usize → Prop} (call : TcpHostRan p.tcp.fictionet_layer_tcpmemoryMemoryInst
      p.storage.tcpLayer m.base.mtu opens now a [(question, answer)] b)
      (rel : ∃ log events, TcpRel p.tcp.fictionet_layer_tcpmemoryMemoryInst p.storage.tcpLayer m.base.tcpCfg
        m.base.tcpKey m.base.cookieKey m.base.mtu a log events) :
      ∃ log events, TcpRel p.tcp.fictionet_layer_tcpmemoryMemoryInst p.storage.tcpLayer m.base.tcpCfg
        m.base.tcpKey m.base.cookieKey m.base.mtu b log events :=
    let ⟨_, _, rel⟩ := rel
    ⟨_, _, (call.related rel).choose_spec⟩
  have pulled {a b up} (held : I a ∧ ∃ log events, TcpRel p.tcp.fictionet_layer_tcpmemoryMemoryInst p.storage.tcpLayer
        m.base.tcpCfg m.base.tcpKey m.base.cookieKey m.base.mtu a log events)
      (run : TcpTop.pull p.tcp.fictionet_layer_tcpmemoryMemoryInst a before.sockets.tcp.now = ok (up, b)) :
      I b ∧ ∃ log events, TcpRel p.tcp.fictionet_layer_tcpmemoryMemoryInst p.storage.tcpLayer m.base.tcpCfg m.base.tcpKey
        m.base.cookieKey m.base.mtu b log events :=
    ⟨pull held.2.choose_spec.choose_spec held.1 run,
      ran (opens := fun _ => False) (.call (now := before.sockets.tcp.now) (memoryOf := fun _ => none) (question := .inr (.inr ())) (answer := .inr (.inr up)) trivial trivial
        (by simp only [_root_.TcpTop.pull] at run; simp only [run, Std.bind_ok, Std.uncurry_apply_pair]) (.nil _)) held.2⟩
  obtain ⟨⟨kept, _⟩, _, same⟩ := end_egress_poll_keeps p.storage.tcpMemory
    (fun at_ held run => pulled held ((at_.elim (·.trans clocked.symm) id) ▸ run))
    (fun {_ _ at_ did memoryOf sizes} ⟨held, rel⟩ sized run => ⟨settle rel.choose_spec.choose_spec held run,
      ran (opens := (· = at_)) (.call (now := 0#u64) (memoryOf := memoryOf) (question := .inr (.inl (at_, sizes)))
        (answer := .inr (.inl did)) sized rfl
        (by simp only [run, Std.bind_ok, Std.uncurry_apply_pair]) (.nil _))
        rel⟩)
    run ⟨held, _, _, at_.tcp_rel synced⟩
  exact ⟨kept, same⟩

/-- **It leaves TCP at rest.** -/
theorem sweep_tcp_rests {before : p.State} {m : PublicModel p} {swept : Bool} {next : p.Sockets}
    (at_ : PublicPollAt p before m) (synced : PublicSynced p before m)
    (rests : TcpAtRest p before.sockets.tcp before.ifaceState.stack.last_now)
    (run : sockets.upper.SocketSet.end_egress_poll p.tcp p.udp before.sockets before.ifaceState.stack.last_now =
      ok (swept, next)) : TcpAtRest p next.tcp before.ifaceState.stack.last_now := by
  obtain ⟨time, t, later, rests⟩ := rests
  obtain ⟨rests, same⟩ := sweep_tcp_keeps at_ synced
    (fun _ rests pull => TcpTop.RestsAt.pull p.storage.tcpLayer rests (time ▸ later) pull)
    (fun rel rests settle => TcpTop.RestsAt.settle rests rel settle) run time rests
  exact ⟨same.trans time, t, later, rests⟩

/-- A TCP at rest at the clock of the stack wakes after it. -/
theorem TcpAtRest.wake_later {state : p.State} {m : PublicModel p} (at_ : PublicPollAt p state m)
    (synced : PublicSynced p state m) (rests : TcpAtRest p state.sockets.tcp state.ifaceState.stack.last_now)
    {wake : U64} (read : tcpHostWake p.tcp state.sockets = ok wake) :
    state.ifaceState.stack.last_now.val < wake.val := by
  obtain ⟨_, _, later, rests⟩ := rests
  exact rests.wake_later (at_.tcp_rel synced) later (by have := at_.clock_early; omega) read

end StackGlue.Poll
