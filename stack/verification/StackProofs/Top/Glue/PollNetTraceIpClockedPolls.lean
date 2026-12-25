import StackProofs.Top.Glue.PollNetTraceIpClockedEgress
import StackProofs.Top.Glue.PollNetTraceIpPoll
import StackProofs.Top.Glue.PollEntryPrefixLowerReadiness
import StackProofs.Top.Glue.PollPublicMaintenanceFields

/-! # The time a poll gives IP

A poll moves the stack's clock once, in its first step. Every call of IP it lists is given the clock
that step left, and the poll returns the stack with that clock. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

section Parts

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {tcp : sockets.TcpMemory TM TE B G C O}
  {udp : sockets.UdpMemory UM UE U P Rows Addr}

/-- The configure an interface owes leaves the stack's clock. -/
theorem routes_keep_clock {timed cfg : iface.InterfaceOf R MB}
    (owed : (if timed.changed then iface.InterfaceOf.routes_due timed else ok timed) = ok cfg)
    (ready : LowerStackReady timed.stack) :
    LowerStackReady cfg.stack ∧ cfg.stack.last_now = timed.stack.last_now := by
  split at owed
  · obtain ⟨kept, clock, _⟩ := routes_due_keeps_ready owed ready
    exact ⟨kept, clock⟩
  · cases Library.ok_inj owed; exact ⟨ready, rfl⟩

/-- `set_acquiring4`, when the poll calls it, leaves the stack's clock. -/
theorem acquiring_keeps_clock {acquiring on : Bool} {s out : Stack R MB}
    (ran : (if acquiring then Stack.set_acquiring4 s on else ok s) = ok out) (ready : LowerStackReady s) :
    LowerStackReady out ∧ out.last_now = s.last_now := by
  split at ran
  · exact set_acquiring4_keeps_ready ran ready
  · cases Library.ok_inj ran; exact ⟨ready, rfl⟩

theorem StandaloneEgressEntry.keeps_clock {cfg final : iface.InterfaceOf R MB}
    {before synced last : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (entered : StandaloneEgressEntry tcp udp cfg before synced final last) (ready : LowerStackReady cfg.stack) :
    LowerStackReady final.stack ∧ final.stack.last_now = cfg.stack.last_now := by
  cases entered with
  | matched _ pull =>
    obtain ⟨kept, clock, _⟩ := pull_phase_keeps_ready tcp udp pull ready
    exact ⟨kept, clock⟩
  | regular _ _ _ pull =>
    obtain ⟨kept, clock, _⟩ := pull_phase_keeps_ready tcp udp pull ready
    exact ⟨kept, clock⟩
  | acquiring _ _ _ _ _ pull _ =>
    obtain ⟨kept, clock, _⟩ := pull_phase_keeps_ready tcp udp pull ready
    exact ⟨kept, clock⟩

theorem IngressSingleEntry.keeps_clock {cfg ready_ : iface.InterfaceOf R MB} {acquiring active : Bool}
    {before last : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (entered : IngressSingleEntry tcp udp cfg before acquiring active ready_ last) (ready : LowerStackReady cfg.stack) :
    LowerStackReady ready_.stack ∧ ready_.stack.last_now = cfg.stack.last_now := by
  cases entered with
  | matched _ pull =>
    obtain ⟨kept, clock, _⟩ := pull_phase_keeps_ready tcp udp pull ready
    exact ⟨kept, clock⟩
  | regular _ _ _ pull =>
    obtain ⟨kept, clock, _⟩ := pull_phase_keeps_ready tcp udp pull ready
    exact ⟨kept, clock⟩
  | acquiring _ _ _ pull _ =>
    obtain ⟨kept, clock, _⟩ := pull_phase_keeps_ready tcp udp pull ready
    exact ⟨kept, clock⟩

theorem IngressSingleReceive.keeps_clock {acquiring active : Bool} {eff : time.Instant}
    {ready_ out : EgressState R MB D TM UM TE UE B G C O U P Rows Addr} {frame : Option (Slice U8)}
    {answer : iface.PollIngressSingleResult}
    (run : IngressSingleReceive driver tcp udp acquiring active eff ready_ frame answer out)
    (ready : LowerStackReady ready_.ifaceState.stack) :
    out.ifaceState.stack.last_now = ready_.ifaceState.stack.last_now := by
  cases run with
  | empty => rfl
  | frame _ _ enter deliver leave _ pull _ _ =>
    obtain ⟨r1, c1⟩ := acquiring_keeps_clock enter ready
    obtain ⟨r2, c2⟩ := deliver_frame_keeps_ready _ deliver r1
    obtain ⟨r3, c3⟩ := acquiring_keeps_clock leave r2
    obtain ⟨_, c4, _⟩ := pull_phase_keeps_ready tcp udp pull r3
    exact Eq.trans c4 (c3.trans (c2.trans c1))

end Parts

variable {p : PublicProfile}

local notation "Steps" => List (IpStepMade p.R p.MB p.TransportTurn)

theorem RoutesSteps.clocked {timed cfg : p.Iface} {steps : Steps} (made : RoutesSteps p timed cfg steps) :
    IpCallsAt timed.stack.last_now (ipCallsOf steps) := by
  unfold RoutesSteps at made
  split at made
  · obtain ⟨_, _, rfl⟩ := made
    exact .step (.cons rfl (.none _)) .noSteps
  · rw [made]; exact .noSteps

theorem acquiringStep_clocked (on : Bool) (before after : Stack p.R p.MB) {rest : Steps} {tick : U64}
    (same : before.last_now = tick) (then_ : IpCallsAt tick (ipCallsOf rest)) :
    IpCallsAt tick (ipCallsOf (acquiringStep p on before after :: rest)) :=
  IpCallsAt.step (kind := .acquiring on) (.cons same (.none _)) then_

theorem PullSteps.clocked {s : Stack p.R p.MB} {set : p.Sockets} {steps : Steps} (made : PullSteps p s set steps) :
    IpCallsAt s.last_now (ipCallsOf steps) := by
  obtain ⟨_, calls, rfl⟩ := made
  exact .step calls.clocked .noSteps

/-- A frame taken in, on either medium and while an address is being acquired or not, leaves the stack
ready and its clock where it was. -/
theorem delivered_keeps_clock (isIp acquiring : Bool) {st st' : Stack p.R p.MB} {ss ss' : p.Sockets} {frame : Slice U8}
    (delivered : deliverForBranch isIp acquiring p.tcp p.udp st ss frame = ok (st', ss')) (ready : LowerStackReady st) :
    LowerStackReady st' ∧ st'.last_now = st.last_now := by
  unfold deliverForBranch at delivered
  cases acquiring with
  | true => exact deliver_frame_keeps_ready (socketUpper p.tcp p.udp) delivered ready
  | false =>
    cases isIp with
    | true => exact deliver_frame_ip_keeps_ready (socketUpper p.tcp p.udp) delivered ready
    | false => exact deliver_frame_eth_keeps_ready (socketUpper p.tcp p.udp) delivered ready

theorem FrameSteps.clocked {isIp acquiring : Bool} {eff : time.Instant} {s : p.State} {steps : Steps}
    (made : FrameSteps p isIp acquiring eff s steps) (ready : LowerStackReady s.ifaceState.stack) :
    IpCallsAt s.ifaceState.stack.last_now (ipCallsOf steps) := by
  induction made with
  | stop => exact .noSteps
  | frame _ made delivered _ _ ih =>
    obtain ⟨ready', same⟩ := delivered_keeps_clock _ _ delivered ready
    exact .step (frameCalls_clocked made) (by rw [← same]; exact ih ready')

/-- The frames of a poll and the pulls around them: every call is given the clock they began with, and
they leave it. -/
theorem ReceiveSteps.clocked {cfg : p.Iface} {eff : time.Instant} {dev : p.D} {first : p.Sockets} {acquiring : Bool}
    {input : PollEgressInput p.R p.MB p.D p.TM p.UM p.TE p.UE p.B p.G p.C p.O p.U p.P p.Rows p.Addr} {steps : Steps}
    (made : ReceiveSteps p cfg eff dev first acquiring input steps) (ready : LowerStackReady cfg.stack) :
    IpCallsAt cfg.stack.last_now (ipCallsOf steps) ∧ LowerStackReady input.state.ifaceState.stack ∧
      input.state.ifaceState.stack.last_now = cfg.stack.last_now := by
  cases made with
  | @regular _ _ _ _ ready_ final _ _ rx _ _ _ _ firstPull first_ ran taken pulled pull_ =>
    obtain ⟨r1, c1, _⟩ := pull_phase_keeps_ready p.tcp p.udp firstPull ready
    obtain ⟨r2, c2, _⟩ : LowerStackReady rx.ifaceState.stack ∧ rx.ifaceState.stack.last_now = ready_.stack.last_now ∧
        rx.ifaceState.now = ready_.now := receive_frames_keeps_ready _ _ p.driver p.tcp p.udp ran r1
    obtain ⟨r3, c3, _⟩ := pull_phase_keeps_ready p.tcp p.udp pulled r2
    refine ⟨.steps (.steps first_.clocked ?_) ?_, r3, c3.trans (c2.trans c1)⟩
    · rw [← c1]; exact taken.clocked r1
    · rw [← c1, ← c2]; exact pull_.clocked
  | @acquiring _ _ _ _ _ _ _ _ ready_ final open_ closed rx _ _ _ firstPull first_ _ enter ran taken leave lastPull last_
      _ =>
    obtain ⟨r1, c1, _⟩ := pull_phase_keeps_ready p.tcp p.udp firstPull ready
    obtain ⟨r2, c2⟩ := set_acquiring4_keeps_ready enter r1
    obtain ⟨r3, c3, _⟩ : LowerStackReady rx.ifaceState.stack ∧ rx.ifaceState.stack.last_now = open_.last_now ∧
        rx.ifaceState.now = ready_.now := receive_frames_keeps_ready _ _ p.driver p.tcp p.udp ran r2
    obtain ⟨r4, c4⟩ := set_acquiring4_keeps_ready leave r3
    obtain ⟨r5, c5, _⟩ : LowerStackReady final.stack ∧ final.stack.last_now = closed.last_now ∧
        final.now = rx.ifaceState.now := pull_phase_keeps_ready p.tcp p.udp lastPull r4
    refine ⟨.steps (.steps first_.clocked (acquiringStep_clocked _ _ _ c1 ?_))
      (acquiringStep_clocked _ _ _ (c3.trans (c2.trans c1)) ?_), r5, c5.trans (c4.trans (c3.trans (c2.trans c1)))⟩
    · rw [← c1, ← c2]; exact taken.clocked r2
    · rw [← c1, ← c2, ← c3, ← c4]; exact last_.clocked

theorem SingleFrameSteps.clocked {acquiring active : Bool} {eff : time.Instant} {ready_ : p.State} {steps : Steps}
    (made : SingleFrameSteps p acquiring active eff ready_ steps) (ready : LowerStackReady ready_.ifaceState.stack) :
    IpCallsAt ready_.ifaceState.stack.last_now (ipCallsOf steps) := by
  cases made with
  | empty => exact .noSteps
  | frame _ enter made deliver leave pulled =>
    obtain ⟨r1, c1⟩ := acquiring_keeps_clock enter ready
    obtain ⟨r2, c2⟩ := deliver_frame_keeps_ready _ deliver r1
    obtain ⟨_, c3⟩ := acquiring_keeps_clock leave r2
    refine .steps (.steps ?_ (.step ?_ ?_)) ?_
    · split
      · exact acquiringStep_clocked _ _ _ rfl .noSteps
      · exact .noSteps
    · rw [← c1]; exact frameCalls_clocked made
    · split
      · exact acquiringStep_clocked _ _ _ (c2.trans c1) .noSteps
      · exact .noSteps
    · rw [← c1, ← c2, ← c3]; exact pulled.clocked

/-- **`poll`**: every call of IP is given the clock its first step left, and the stack it returns has
that clock. -/
theorem PollSteps.clocked {start : p.State} {timestamp : time.Instant} {steps : Steps}
    (made : PollSteps p start timestamp steps) (ready : LowerStackReady start.ifaceState.stack) :
    ∃ eff timed, iface.InterfaceOf.advance_time start.ifaceState timestamp = ok (eff, timed) ∧
      IpCallsAt timed.stack.last_now (ipCallsOf steps) ∧
      ∀ (answer : iface.PollResult) (out : p.State),
        iface.InterfaceOf.poll p.driver p.tcp p.udp start.ifaceState timestamp start.dev start.sockets =
          ok (answer, out.toTuple) → out.ifaceState.stack.last_now = timed.stack.last_now := by
  obtain ⟨eff, timed, cfg, acquiring, first, input, routes, receive, egress, advance, owed, _, before, a, b, c, rfl⟩ :=
    made
  obtain ⟨r0, _, _⟩ := advance_time_keeps_ready advance ready
  obtain ⟨r1, c1⟩ := routes_keep_clock owed r0
  obtain ⟨frames, r2, c2⟩ := b.clocked r1
  refine ⟨eff, timed, advance, .steps (.steps a.clocked ?_) ?_, ?_⟩
  · rw [← c1]; exact frames
  · rw [← c1, ← c2]; exact c.clocked r2
  · intro answer out run
    obtain ⟨input', mid, _, _, before', loop, _, _, last, _⟩ :=
      (public_poll_run_iff p.driver p.tcp p.udp start out timestamp answer).mp run
    obtain rfl := Library.ok_inj (before.symm.trans before')
    obtain ⟨_, _, c3⟩ := egress_loop_keeps_ready loop r2
    rw [← last]
    exact c3.trans (c2.trans c1)

/-- **`poll_egress`**, the same. -/
theorem PollEgressSteps.clocked {start : p.State} {timestamp : time.Instant} {steps : Steps}
    (made : PollEgressSteps p start timestamp steps) (ready : LowerStackReady start.ifaceState.stack) :
    ∃ eff timed, iface.InterfaceOf.advance_time start.ifaceState timestamp = ok (eff, timed) ∧
      IpCallsAt timed.stack.last_now (ipCallsOf steps) ∧
      ∀ (answer : iface.PollResult) (out : p.State),
        iface.egress.InterfaceOf.poll_egress p.driver p.tcp p.udp start.ifaceState timestamp start.dev start.sockets =
          ok (answer, out.toTuple) → out.ifaceState.stack.last_now = timed.stack.last_now := by
  obtain ⟨eff, timed, cfg, synced, isIp, entry, mid, changed, swept, answer', out', acquiring, first, routes, pull,
    egress, run, _, a, b, c, rfl⟩ := made
  obtain ⟨r0, _, _⟩ := advance_time_keeps_ready run.advance ready
  obtain ⟨r1, c1⟩ := routes_keep_clock run.routes r0
  obtain ⟨r2, c2⟩ := run.entered.keeps_clock r1
  refine ⟨eff, timed, run.advance, .steps (.steps a.clocked ?_) ?_, ?_⟩
  · rw [← c1]; exact b.clocked
  · rw [← c1, ← c2]; exact c.clocked r2
  · intro answer out ran
    obtain ⟨_, same⟩ := Library.ok_pair_inj
      (((standalone_egress_run_iff p.driver p.tcp p.udp).mpr ⟨_, _, _, _, _, _, _, _, _, run⟩).symm.trans ran)
    have whole : out'.ifaceState = out.ifaceState := congrArg (·.1) same
    have kept : out'.ifaceState = mid.ifaceState := by
      have final := congrArg EgressState.ifaceState run.final
      exact final
    obtain ⟨_, _, c3⟩ := egress_loop_keeps_ready run.loop r2
    rw [← whole, kept]
    exact c3.trans (c2.trans c1)

/-- **`poll_ingress_single`**, the same. -/
theorem PollIngressSingleSteps.clocked {start : p.State} {timestamp : time.Instant} {steps : Steps}
    (made : PollIngressSingleSteps p start timestamp steps) (ready : LowerStackReady start.ifaceState.stack) :
    ∃ eff timed, iface.InterfaceOf.advance_time start.ifaceState timestamp = ok (eff, timed) ∧
      IpCallsAt timed.stack.last_now (ipCallsOf steps) ∧
      ∀ (answer : iface.PollIngressSingleResult) (out : p.State),
        iface.ingress.InterfaceOf.poll_ingress_single p.driver p.tcp p.udp start.ifaceState timestamp start.dev
          start.sockets = ok (answer, out.toTuple) → out.ifaceState.stack.last_now = timed.stack.last_now := by
  obtain ⟨eff, timed, cfg, acquiring, active, ready_, frame, answer', out', first, routes, pull, single, run, _, a, b, c,
    rfl⟩ := made
  obtain ⟨r0, _, _⟩ := advance_time_keeps_ready run.advance ready
  obtain ⟨r1, c1⟩ := routes_keep_clock run.routes r0
  obtain ⟨r2, c2⟩ := run.entry.keeps_clock r1
  refine ⟨eff, timed, run.advance, .steps (.steps a.clocked ?_) ?_, ?_⟩
  · rw [← c1]; exact b.clocked
  · rw [← c1, ← c2]; exact c.clocked r2
  · intro answer out ran
    obtain ⟨_, same⟩ := Library.ok_pair_inj ((ingress_single_run_iff.mpr ⟨_, _, _, _, _, _, _, run⟩).symm.trans ran)
    have whole : out'.ifaceState = out.ifaceState := congrArg (·.1) same
    rw [← whole]
    exact (run.receive.keeps_clock r2).trans (c2.trans c1)

/-- **`poll_maintenance`**, the same. -/
theorem PollMaintenanceSteps.clocked {start : p.Iface} {set : p.Sockets} {timestamp : time.Instant} {steps : Steps}
    (made : PollMaintenanceSteps p start set timestamp steps) (ready : LowerStackReady start.stack) :
    ∃ eff timed, iface.InterfaceOf.advance_time start timestamp = ok (eff, timed) ∧
      IpCallsAt timed.stack.last_now (ipCallsOf steps) ∧
      ∀ (out : p.Iface) (ss ss' : p.Sockets),
        iface.InterfaceOf.poll_maintenance p.tcp p.udp start timestamp ss = ok (out, ss') →
          out.stack.last_now = timed.stack.last_now := by
  obtain ⟨eff, timed, cfg, _, routes, pull, advance, owed, -, a, b, rfl⟩ := made
  obtain ⟨r0, _, _⟩ := advance_time_keeps_ready advance ready
  obtain ⟨r1, c1⟩ := routes_keep_clock owed r0
  refine ⟨eff, timed, advance, .steps a.clocked ?_, ?_⟩
  · rw [← c1]; exact b.clocked
  · intro out ss ss' run
    obtain ⟨_, _, _, _, _, again, routed, -, last⟩ := poll_maintenance_ran run
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj (advance.symm.trans again)
    obtain rfl := Library.ok_inj (owed.symm.trans routed)
    exact (pull_phase_keeps_ready _ _ last r1).2.1.trans c1

#print axioms PollSteps.clocked
#print axioms PollEgressSteps.clocked
#print axioms PollIngressSingleSteps.clocked
#print axioms PollMaintenanceSteps.clocked

end StackGlue.Poll
