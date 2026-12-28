import StackProofs.Effect.Sockets.EndEgressPoll
import StackProofs.Effect.Sockets.FinishPoll
import StackProofs.Top.Glue.PollPublicPollJoinCalls
import StackProofs.Top.Glue.PollReturnsFailedLookup
import StackProofs.Top.Glue.PollReturnsFrame
import StackProofs.Top.Glue.PollReturnsPullPhase
import StackProofs.Top.Glue.PollReturnsSweep
import StackProofs.Top.Glue.PollReturnsUdpPull
import StackProofs.Effect.Stack.ConfigGen
import TcpLayer.Top.Calls.HeldTextWaits

/-! # The steps of a poll from one live state to the next

A state is live when it is reached and TCP has the device MTU. Each step returns from a live state
and leaves one: it returns by its own theorem, and the state after it is live by its step law. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {b : PublicBase p}

def PollLive (b : PublicBase p) (s : p.State) : Prop :=
  ∃ m, m.base = b ∧ PublicReached p s m ∧ PublicSynced p s m

/-- Before TCP has it. -/
def PollEntered (b : PublicBase p) (s : p.State) : Prop := ∃ m, m.base = b ∧ PublicReached p s m

/-- What the caller's memory and the two open statements give. -/
structure PollPremises (p : PublicProfile) : Prop where
  addresses : AddressesSet p
  routes : RoutesReturn p
  fitting : FittingArrivalReturns

private theorem live_after {s next : p.State} {m : PublicModel p} {d} {e : PublicModel p → Prop} {told : Prop}
    (base : m.base = b) (ran : PublicPollRan (told := told) p s next m d fun after => PublicSynced p next after ∧
      e after) : PollLive b next := by
  obtain ⟨after, _, follows, _, _, _, _, _, _, _, _, there, synced, _⟩ := ran
  exact ⟨after, follows.base.trans base, there, synced⟩

theorem PollEntered.slow_sync {s : p.State} (entered : PollEntered b s) (premises : PollPremises p) :
    ∃ next, iface.InterfaceOf.sync_sockets_slow p.tcp p.udp s.ifaceState s.sockets = ok next ∧
      PollLive b (s.withSockets next) := by
  obtain ⟨m, base, reached⟩ := entered
  obtain ⟨next, run, _⟩ := reached.pollTables.sync_sockets_slow premises.addresses s.ifaceState
  exact ⟨next, run, live_after base (public_poll_step_laws p |>.slowSync run m reached)⟩

theorem PollEntered.matched {s : p.State} (entered : PollEntered b s)
    (same : s.sockets.config_gen = s.ifaceState.stack.config_gen) : PollLive b s := by
  obtain ⟨m, base, reached⟩ := entered
  exact ⟨m, base, reached, PublicPollAt.synced_of_settled reached (.inr same)⟩

theorem PollLive.pull_phase {s : p.State} (live : PollLive b s) (premises : PollPremises p) :
    ∃ quiet next set, iface.InterfaceOf.pull_phase p.tcp p.udp s.ifaceState s.sockets = ok (quiet, next, set) ∧
      PollLive b ⟨next, s.dev, set⟩ := by
  obtain ⟨m, base, reached, synced⟩ := live
  obtain ⟨quiet, next, set, run⟩ := reached.pull_phase_returns (failed_lookup_returns p) (reports_pull_returns p)
    premises.addresses
  exact ⟨quiet, next, set, run, live_after base (public_poll_step_laws p |>.pullPhase run m reached synced)⟩

theorem PollLive.bootstrap_read {s : p.State} (live : PollLive b s) :
    ∃ active next, sockets.upper.SocketSet.refresh_ipv4_bootstrap p.tcp p.udp s.sockets = ok (active, next) ∧
      PollLive b (s.withSockets next) := by
  obtain ⟨m, base, reached, synced⟩ := live
  obtain ⟨active, next, run, _⟩ := bootstrap_read_returns p reached.pollTables
  exact ⟨active, next, run, live_after base (public_poll_step_laws p |>.bootstrapRead run m reached synced)⟩

theorem PollEntered.prepare {s : p.State} (entered : PollEntered b s) (premises : PollPremises p) :
    ∃ active next, iface.InterfaceOf.prepare_sockets_bootstrap p.tcp p.udp s.ifaceState s.sockets = ok (active, next) ∧
      PollLive b (s.withSockets next) := by
  obtain ⟨needs, asks⟩ := needs_config_sync_returns s.sockets.config_gen s.ifaceState.stack.config_gen
  obtain ⟨mid, sync, live⟩ : ∃ mid, (if needs then iface.InterfaceOf.sync_sockets_slow p.tcp p.udp s.ifaceState s.sockets
      else ok s.sockets) = ok mid ∧ PollLive b (s.withSockets mid) := by
    cases needs with
    | true => exact entered.slow_sync premises
    | false =>
      obtain ⟨m, base, reached⟩ := entered
      exact ⟨s.sockets, rfl, m, base, reached, PublicPollAt.synced_of_settled reached (.inl asks)⟩
  obtain ⟨active, next, read, live⟩ := live.bootstrap_read
  refine ⟨active, next, ?_, live⟩
  unfold iface.InterfaceOf.prepare_sockets_bootstrap
  simp only [StackEffect.config_gen_eq]
  simp only [asks, sync, Std.bind_ok]
  exact read

theorem PollLive.entered {s : p.State} (live : PollLive b s) : PollEntered b s :=
  let ⟨m, base, reached, _⟩ := live; ⟨m, base, reached⟩

theorem PollLive.acquiring {s : p.State} (live : PollLive b s) (active : Bool) :
    ∃ next, Stack.set_acquiring4 s.ifaceState.stack active = ok next ∧ PollLive b (s.withStack next) := by
  obtain ⟨m, base, reached, synced⟩ := live
  obtain ⟨next, run⟩ : ∃ next, Stack.set_acquiring4 s.ifaceState.stack active = ok next := by
    obtain ⟨_, _, ip⟩ : ∃ l h, IpNativeUnifiedRel m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart
        s.ifaceState.stack.ip l h := by
      rcases reached.lower.lower with staged | aligned
      · exact ⟨_, _, staged.ip⟩
      · exact ⟨_, _, aligned.ip⟩
    have returns : ∀ on, ∃ ip', fictionet_layer_ip.Ip.set_acquiring4
        (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage4ArrayU8MBArrayPathMtu461ArrayPmtu661 p.R p.MB)
        s.ifaceState.stack.ip on = ok ip' := fun on => let ⟨ip', run, _⟩ := ip.set_acquiring4_step on; ⟨ip', run⟩
    unfold Stack.set_acquiring4
    split
    · obtain ⟨_, run⟩ := returns (active && true)
      simp only [run, Std.bind_ok]; exact ⟨_, rfl⟩
    · obtain ⟨_, run⟩ := returns (active && false)
      simp only [run, Std.bind_ok]; exact ⟨_, rfl⟩
  exact ⟨next, run, live_after base (public_poll_step_laws p |>.acquiring run m reached synced)⟩

theorem PollLive.arrivalMark {s : p.State} (live : PollLive b s) (mark : Bool) :
    PollLive b (s.withSockets { s.sockets with arrived_changed := mark }) := by
  obtain ⟨m, base, reached, synced⟩ := live
  exact ⟨m, base, PublicPollAt.arrivalMark reached mark, synced⟩

/-- One frame the device gave, delivered and released. -/
theorem PollLive.frame {s : p.State} (live : PollLive b s) (premises : PollPremises p) {now : time.Instant}
    {frame : Slice U8} {lent released : p.D} (receive : p.driver.receive s.dev now = ok (some frame, lent))
    (release : p.driver.release lent = ok released) : ∃ stack set,
      Stack.deliver_frame (socketUpper p.tcp p.udp) s.ifaceState.stack s.sockets frame = ok (stack, set) ∧
      PollLive b ⟨{ s.ifaceState with stack }, released, set⟩ := by
  obtain ⟨m, base, reached, synced⟩ := live
  obtain ⟨stack, set, run⟩ := reached.deliver_frame_returns synced premises.fitting frame
  exact ⟨stack, set, run, live_after base (public_poll_step_laws p |>.frame receive run release m reached synced)⟩

theorem PollLive.sweep {s : p.State} (live : PollLive b s) : ∃ swept next,
    sockets.upper.SocketSet.end_egress_poll p.tcp p.udp s.sockets s.ifaceState.stack.last_now = ok (swept, next) ∧
      PollLive b (s.withSockets next) := by
  obtain ⟨mid, told, m, base, reached, synced⟩ : ∃ mid,
      (s.sockets.tcp.touched = true ∧
        sockets.upper.SocketSet.pull_tcp p.tcp p.udp s.sockets s.ifaceState.stack.last_now = ok mid ∨
        s.sockets.tcp.touched = false ∧ mid = s.sockets) ∧ PollLive b (s.withSockets mid) := by
    rcases Bool.eq_false_or_eq_true s.sockets.tcp.touched with touched | untouched
    · obtain ⟨m, base, reached, synced⟩ := live
      obtain ⟨_, _, run, _⟩ := reached.pollTables.tcp.pull_reports s.ifaceState.stack.last_now
      have tell := (StackEffect.socketSet_pull_tcp_iff (udp := p.udp)).mpr ⟨_, _, run, rfl⟩
      exact ⟨_, .inl ⟨touched, tell⟩, live_after base (public_tcp_reports_ran tell m reached synced)⟩
    · exact ⟨_, .inr ⟨untouched, rfl⟩, live⟩
  obtain ⟨swept, next, run⟩ := sweep_returns p reached.pollTables
  obtain ⟨after, same, there, mtu⟩ := public_swept_reached run reached synced
  exact ⟨swept, next, StackEffect.socketSet_end_egress_poll_iff.mpr ⟨mid, told, run⟩, after, same.trans base, there, mtu⟩

theorem PollLive.finish {s : p.State} (live : PollLive b s) : ∃ swept next,
    sockets.upper.SocketSet.finish_poll p.tcp p.udp s.sockets s.ifaceState.stack.last_now = ok (swept, next) ∧
      PollLive b (s.withSockets next) := by
  obtain ⟨m, base, reached, synced⟩ := live
  let tick := s.ifaceState.stack.last_now
  obtain ⟨host, _, waits, -⟩ := TcpTop.held_text_waits_step (PublicPollAt.tcpLive reached synced).1 tick
  obtain ⟨m, base, reached, synced⟩ := live_after base (public_poll_step_laws p |>.textWaits waits m reached synced)
  let ready := { s.sockets with tcp := { s.sockets.tcp with host, now := tick } }
  have clocked : PublicPollAt p (s.withSockets ready) m := reached.clocked tick host.micros
  obtain ⟨swept, next, run⟩ := sweep_returns p (ss := ready) clocked.pollTables
  obtain ⟨after, same, there, mtu⟩ := public_swept_reached (before := s.withSockets ready) run clocked synced
  exact ⟨swept, next, StackEffect.socketSet_finish_poll_iff.mpr ⟨host, waits, run⟩, after, same.trans base, there, mtu⟩

/-- The octets all UDP sockets hold. -/
theorem PollLive.rx_total {s : p.State} (live : PollLive b s) :
    ∃ total, sockets.udp.UdpSockets.rx_total p.udp s.sockets.udp = ok total := by
  obtain ⟨m, _, reached, _⟩ := live
  have table := reached.pollTables.udp
  have loop : ∀ (k : Nat) (total at_ : Usize), m.base.udpRows.val - at_.val = k →
      ∃ out, sockets.udp.UdpSockets.rx_total_loop p.udp s.sockets.udp m.base.udpRows total at_ = ok out := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k again =>
    intro total at_ left
    rw [sockets.udp.UdpSockets.rx_total_loop.eq_def]
    split
    · rename_i more
      have inside : at_.val < m.base.udpRows.val := more
      obtain ⟨row, _, read⟩ := (udpRowsOkOfLawful p.storage.udpLayer.rows).law.agree s.sockets.udp.udp.rows at_
      obtain ⟨next, added, value⟩ := Library.ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
      have one : (1#usize : Usize).val = 1 := rfl
      rw [read.row, Std.bind_ok]
      cases row <;> simp only [Std.bind_ok, added] <;> exact again _ (by omega) _ _ rfl
    · exact ⟨_, rfl⟩
  obtain ⟨total, run⟩ := loop _ 0#usize 0#usize rfl
  refine ⟨total, ?_⟩
  unfold sockets.udp.UdpSockets.rx_total sockets.udp.UdpSockets.rows
  rw [show fictionet_core.layer.Rows.count _ s.sockets.udp.udp.rows = ok m.base.udpRows from table.count, Std.bind_ok]
  exact run

/-- The start of every poll. -/
theorem PublicReached.enters {before : p.State} {m : PublicModel p} (reached : PublicReached p before m)
    (premises : PollPremises p) (timestamp : time.Instant) : ∃ eff timed ready,
      iface.InterfaceOf.advance_time before.ifaceState timestamp = ok (eff, timed) ∧
      (if timed.changed then iface.InterfaceOf.routes_due timed else ok timed) = ok ready ∧
      PollEntered m.base ((before.withIface ready).withSockets (clockedSockets before.sockets timed.stack.last_now timed.clockMicros)) := by
  obtain ⟨eff, timed, ready, next, clock, configured, there, base⟩ :=
    reached.poll_enters premises.routes timestamp
  exact ⟨eff, timed, ready, clock, configured, next, base, there⟩

#print axioms PollLive.frame
#print axioms PollLive.finish
#print axioms PublicReached.enters

end StackGlue.Poll
