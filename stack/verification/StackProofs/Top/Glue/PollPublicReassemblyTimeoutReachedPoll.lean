import StackProofs.Top.Glue.PollPublicReassemblyTimeoutReachedEgressLoop
import StackProofs.Top.Glue.PollReceivePrep
import StackProofs.Top.Glue.PollPublicReassemblyTimeoutReachedConfigure
import StackProofs.Effect.Time.MaxInstantMs
import StackProofs.Top.Glue.ClockedSockets
import StackProofs.Top.Glue.PollPublicPollEquations

/-! # The polling calls

`poll`, `poll_ingress_single`, `poll_egress` and `poll_maintenance`, with or without an address
change due, on any socket storage and any device: the setting stays, and each slot and each
counter of IPv4 Identifications is as it was or was drawn from in this call under that setting. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip

set_option autoImplicit false

namespace StackGlue.Poll

local macro "pop" h:ident : tactic =>
  `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h)

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}

/-- IP's clock is no later than the stack's, which is one a timestamp can give. -/
structure StackClockOk (s : Stack R MB) : Prop where
  ip : s.ip.host.now.val ≤ s.last_now.val
  bound : s.last_now ≤ facade.MAX_INSTANT_MS

theorem max_instant_below {t : U64} (bound : t ≤ facade.MAX_INSTANT_MS) : t.val < U64.max := by
  have : t.val ≤ facade.MAX_INSTANT_MS.val := bound
  have value : facade.MAX_INSTANT_MS.val = 9223372036854775 := by simp only [StackTime.max_instant_ms_eq]; rfl
  scalar_tac

/-- What a public call does to the times, and the clocks the next call starts from. -/
structure PublicTimed (before after : Stack R MB) : Prop where
  run : IpTimedRun before.ip after.ip
  clock : StackClockOk after

theorem StackTimed.public {before timed after : Stack R MB} (start : StackClockOk before)
    (ip : timed.ip = before.ip) (later : before.last_now.val ≤ timed.last_now.val)
    (bound : timed.last_now ≤ facade.MAX_INSTANT_MS) (stages : StackTimed timed after) :
    PublicTimed before after := by
  obtain ⟨clock, kept⟩ := stages
  rw [ip] at kept
  obtain ⟨run, late⟩ := kept (start.ip.trans later) (max_instant_below bound)
  exact ⟨run, ⟨by rw [clock]; exact late, by rw [clock]; exact bound⟩⟩

/-- The start of every polling call: the clock, then an address change due. -/
theorem public_prefix_timed {before timed configured : iface.InterfaceOf R MB} {out : Stack R MB}
    {timestamp eff : time.Instant} (start : StackClockOk before.stack)
    (advance : iface.InterfaceOf.advance_time before timestamp = ok (eff, timed))
    (routes : (if timed.changed then iface.InterfaceOf.routes_due timed else ok timed) = ok configured)
    (rest : StackTimed configured.stack out) : PublicTimed before.stack out := by
  have due : StackTimed timed.stack configured.stack := by
    cases maintenanceRoutes_iff.mp routes with
    | none _ => exact .refl _
    | configured _ ran => exact stack_configure_timed ran
  cases maintenanceClock_iff.mp ⟨eff, advance⟩ with
  | same _ => exact StackTimed.public start rfl (Nat.le_refl _) start.bound (due.trans rest)
  | @clamped clamped _ clamp =>
    obtain ⟨_, ran, value, _⟩ := clamp_micros_spec before.now.micros before.stack.last_now timestamp.micros
    cases Library.ok_inj (ran.symm.trans clamp)
    obtain ⟨ms, _, msValue, msBound⟩ := micros_to_ms_spec timestamp.micros
    have first : before.stack.last_now.val ≤ facade.MAX_INSTANT_MS.val := start.bound
    have second : ms.val ≤ facade.MAX_INSTANT_MS.val := msBound
    refine StackTimed.public (timed := { before.stack with last_now := clamped.ms }) start rfl ?_ ?_
      (due.trans rest)
    · show before.stack.last_now.val ≤ clamped.ms.val
      omega
    · show clamped.ms.val ≤ facade.MAX_INSTANT_MS.val
      omega

section Calls

variable {driver : device.Device D} {tcp : sockets.TcpMemory TM TE B G C O}
  {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

theorem egress_loop_call_timed {isIp udpEmpty received changed : Bool} {s s' : iface.InterfaceOf R MB}
    {now : time.Instant} {dev dev' : D} {ss ss' : Socks}
    (ran : iface.egress.InterfaceOf.egress_loop isIp driver tcp udp s now dev ss received udpEmpty =
      ok (changed, s', dev', ss')) : StackTimed s.stack s'.stack :=
  (egress_loop_timed ((egress_loop_iff (start := ⟨s, dev, ss⟩) (out := ⟨s', dev', ss'⟩)).mp ran)).1

theorem finish_frame_cycle_timed {isIp udpEmpty received : Bool} {s s' : iface.InterfaceOf R MB}
    {now : time.Instant} {dev dev' : D} {ss ss' : Socks} {answer : iface.PollResult}
    (ran : iface.InterfaceOf.finish_frame_cycle isIp driver tcp udp s now dev ss received udpEmpty =
      ok (answer, s', dev', ss')) : StackTimed s.stack s'.stack := by
  obtain ⟨mid, _, _, loop, _, _, same, _⟩ :=
    (finish_frame_cycle_iff (start := ⟨s, dev, ss⟩) (out := ⟨s', dev', ss'⟩)).1 ran
  have timed := (egress_loop_timed loop).1
  rw [same] at timed
  exact timed

private theorem frames_then_finish {isIp : Bool} {s s' : iface.InterfaceOf R MB} {now : time.Instant}
    {dev dev' : D} {ss ss' : Socks} {answer : iface.PollResult}
    (ran : (do
      let (_, state, sockets) ← iface.InterfaceOf.pull_phase tcp udp s ss
      let (received, state, dev, sockets) ← iface.ingress.InterfaceOf.receive_frames isIp false
        driver tcp udp state now dev sockets
      let (udpEmpty, state, sockets) ← iface.InterfaceOf.pull_phase tcp udp state sockets
      iface.InterfaceOf.finish_frame_cycle isIp driver tcp udp state now dev sockets received udpEmpty) =
      ok (answer, s', dev', ss')) : StackTimed s.stack s'.stack := by
  obtain ⟨⟨_, _, _⟩, pull0, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  obtain ⟨⟨_, _, _, _⟩, receive, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  obtain ⟨⟨_, _, _⟩, pull, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  exact (((pull_phase_timed tcp udp pull0).1.trans
    (receive_frames_timed isIp false driver tcp udp receive).1).trans
    (pull_phase_timed tcp udp pull).1).trans (finish_frame_cycle_timed ran)

private theorem poll_medium_timed {isIp : Bool} {before after : iface.InterfaceOf R MB}
    {timestamp : time.Instant} {dev dev' : D} {ss ss' : Socks} {answer : iface.PollResult}
    (start : StackClockOk before.stack)
    (ran : iface.InterfaceOf.poll_medium isIp driver tcp udp before timestamp dev ss =
      ok (answer, after, dev', ss')) : PublicTimed before.stack after.stack := by
  rw [poll_medium_eq] at ran
  obtain ⟨⟨_, _⟩, advance, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  obtain ⟨s2, routes, ran⟩ := Library.bind_ok_inv ran
  refine public_prefix_timed start advance routes ?_
  split at ran
  · obtain ⟨boot, -, ran⟩ := Library.bind_ok_inv ran
    cases boot with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at ran
      pop ran
      exact frames_then_finish ran
    | true =>
      simp only [↓reduceIte] at ran
      unfold iface.InterfaceOf.acquisition_poll at ran
      obtain ⟨⟨_, _⟩, -, ran⟩ := Library.bind_ok_inv ran
      simp only [Std.uncurry_apply_pair] at ran
      obtain ⟨⟨_, _, _⟩, pull1, ran⟩ := Library.bind_ok_inv ran
      simp only [Std.uncurry_apply_pair] at ran
      obtain ⟨⟨_, _⟩, -, ran⟩ := Library.bind_ok_inv ran
      simp only [Std.uncurry_apply_pair] at ran
      obtain ⟨_, set1, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨⟨_, _, _, _⟩, receive, ran⟩ := Library.bind_ok_inv ran
      simp only [Std.uncurry_apply_pair] at ran
      obtain ⟨_, set2, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨⟨_, s5, _⟩, pull2, ran⟩ := Library.bind_ok_inv ran
      simp only [Std.uncurry_apply_pair] at ran
      obtain ⟨med, -, ran⟩ := Library.bind_ok_inv ran
      have last : StackTimed s5.stack after.stack := by
        cases med with
        | true => simp only [↓reduceIte] at ran; exact finish_frame_cycle_timed ran
        | false => simp only [Bool.false_eq_true, ↓reduceIte] at ran; exact finish_frame_cycle_timed ran
      exact ((((pull_phase_timed tcp udp pull1).1.trans (set_acquiring4_timed set1)).trans
        (receive_frames_timed false true driver tcp udp receive).1).trans (set_acquiring4_timed set2)).trans
        ((pull_phase_timed tcp udp pull2).1.trans last)
  · exact frames_then_finish ran

theorem poll_timed {before after : iface.InterfaceOf R MB} {timestamp : time.Instant} {dev dev' : D}
    {ss ss' : Socks} {answer : iface.PollResult} (start : StackClockOk before.stack)
    (ran : iface.InterfaceOf.poll driver tcp udp before timestamp dev ss =
      ok (answer, after, dev', ss')) : PublicTimed before.stack after.stack := by
  unfold iface.InterfaceOf.poll at ran
  obtain ⟨isIp, -, ran⟩ := Library.bind_ok_inv ran
  cases isIp with
  | true => simp only [↓reduceIte] at ran; exact poll_medium_timed start ran
  | false => simp only [Bool.false_eq_true, ↓reduceIte] at ran; exact poll_medium_timed start ran

private theorem ready_egress_timed {acquiring : Bool} {s s' : iface.InterfaceOf R MB} {now : time.Instant}
    {dev dev' : D} {ss ss' : Socks} {answer : iface.PollResult}
    (ran : iface.egress.InterfaceOf.ready_egress acquiring driver tcp udp s now dev ss =
      ok (answer, s', dev', ss')) : StackTimed s.stack s'.stack := by
  unfold iface.egress.InterfaceOf.ready_egress at ran
  pop ran
  obtain ⟨ip, -, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨s1, _, _, _⟩, loop, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  have timed : StackTimed s.stack s1.stack := by
    cases ip with
    | true =>
      simp only [↓reduceIte] at loop
      obtain ⟨⟨_, _, _, _⟩, run, loop⟩ := Library.bind_ok_inv loop
      simp only [Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at loop
      obtain ⟨rfl, -⟩ := loop
      exact egress_loop_call_timed run
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at loop
      obtain ⟨⟨_, _, _, _⟩, run, loop⟩ := Library.bind_ok_inv loop
      simp only [Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at loop
      obtain ⟨rfl, -⟩ := loop
      exact egress_loop_call_timed run
  obtain ⟨⟨_, _⟩, -, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  pop ran
  obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj ran)
  exact timed

theorem poll_egress_timed {before after : iface.InterfaceOf R MB} {timestamp : time.Instant} {dev dev' : D}
    {ss ss' : Socks} {answer : iface.PollResult} (start : StackClockOk before.stack)
    (ran : iface.egress.InterfaceOf.poll_egress driver tcp udp before timestamp dev ss =
      ok (answer, after, dev', ss')) : PublicTimed before.stack after.stack := by
  rw [poll_egress_eq] at ran
  obtain ⟨⟨_, _⟩, advance, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  obtain ⟨s2, routes, ran⟩ := Library.bind_ok_inv ran
  refine public_prefix_timed start advance routes ?_
  split at ran
  · obtain ⟨boot, -, ran⟩ := Library.bind_ok_inv ran
    cases boot with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at ran
      pop ran
      obtain ⟨⟨_, _, _⟩, pull, ran⟩ := Library.bind_ok_inv ran
      simp only [Std.uncurry_apply_pair] at ran
      exact (pull_phase_timed tcp udp pull).1.trans (ready_egress_timed ran)
    | true =>
      simp only [↓reduceIte] at ran
      unfold iface.egress.InterfaceOf.acquisition_egress at ran
      obtain ⟨⟨_, _⟩, -, ran⟩ := Library.bind_ok_inv ran
      simp only [Std.uncurry_apply_pair] at ran
      obtain ⟨⟨_, _, _⟩, pull, ran⟩ := Library.bind_ok_inv ran
      simp only [Std.uncurry_apply_pair] at ran
      exact (pull_phase_timed tcp udp pull).1.trans (ready_egress_timed ran)
  · obtain ⟨⟨_, _, _⟩, pull, ran⟩ := Library.bind_ok_inv ran
    simp only [Std.uncurry_apply_pair] at ran
    exact (pull_phase_timed tcp udp pull).1.trans (ready_egress_timed ran)

private theorem socket_ingress_timed {acquiring : Bool} {s s' : iface.InterfaceOf R MB} {now : time.Instant}
    {dev dev' : D} {ss ss' : Socks} {answer : iface.PollIngressSingleResult}
    (ran : iface.ingress.InterfaceOf.socket_ingress acquiring driver tcp udp s now dev ss =
      ok (answer, s', dev', ss')) : StackTimed s.stack s'.stack := by
  unfold iface.ingress.InterfaceOf.socket_ingress at ran
  obtain ⟨⟨_, active⟩, -, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  obtain ⟨⟨frame, _⟩, -, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  cases frame with
  | none => obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj ran); exact .refl _
  | some frame =>
    dsimp only at ran
    pop ran
    obtain ⟨⟨st, _⟩, deliver, ran⟩ := Library.bind_ok_inv ran
    simp only [Std.uncurry_apply_pair] at ran
    have first : StackTimed s.stack st := by
      cases acquiring with
      | true =>
        simp only [↓reduceIte] at deliver
        obtain ⟨_, set1, deliver⟩ := Library.bind_ok_inv deliver
        obtain ⟨⟨_, _⟩, taken, deliver⟩ := Library.bind_ok_inv deliver
        simp only [Std.uncurry_apply_pair] at deliver
        obtain ⟨_, set2, deliver⟩ := Library.bind_ok_inv deliver
        cases (Library.ok_pair_inj deliver).1
        exact ((set_acquiring4_timed set1).trans (deliver_frame_timed _ taken)).trans
          (set_acquiring4_timed set2)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at deliver
        exact deliver_frame_timed _ deliver
    pop ran
    obtain ⟨⟨_, s1, _⟩, pull, ran⟩ := Library.bind_ok_inv ran
    simp only [Std.uncurry_apply_pair] at ran
    have timed : StackTimed s.stack s1.stack := first.trans (pull_phase_timed tcp udp pull).1
    pop ran
    obtain ⟨⟨_, _⟩, -, ran⟩ := Library.bind_ok_inv ran
    simp only [Std.uncurry_apply_pair] at ran
    pop ran
    split at ran <;> (obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj ran); exact timed)

theorem poll_ingress_single_timed {before after : iface.InterfaceOf R MB} {timestamp : time.Instant}
    {dev dev' : D} {ss ss' : Socks} {answer : iface.PollIngressSingleResult}
    (start : StackClockOk before.stack)
    (ran : iface.ingress.InterfaceOf.poll_ingress_single driver tcp udp before timestamp dev ss =
      ok (answer, after, dev', ss')) : PublicTimed before.stack after.stack := by
  rw [poll_ingress_single_eq] at ran
  obtain ⟨⟨_, _⟩, advance, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  obtain ⟨s2, routes, ran⟩ := Library.bind_ok_inv ran
  refine public_prefix_timed start advance routes ?_
  split at ran
  · obtain ⟨boot, -, ran⟩ := Library.bind_ok_inv ran
    cases boot with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at ran
      pop ran
      obtain ⟨⟨_, _, _⟩, pull, ran⟩ := Library.bind_ok_inv ran
      simp only [Std.uncurry_apply_pair] at ran
      exact (pull_phase_timed tcp udp pull).1.trans (socket_ingress_timed ran)
    | true =>
      simp only [↓reduceIte] at ran
      unfold iface.ingress.InterfaceOf.acquisition_ingress at ran
      obtain ⟨⟨_, _⟩, -, ran⟩ := Library.bind_ok_inv ran
      simp only [Std.uncurry_apply_pair] at ran
      obtain ⟨⟨_, _, _⟩, pull, ran⟩ := Library.bind_ok_inv ran
      simp only [Std.uncurry_apply_pair] at ran
      exact (pull_phase_timed tcp udp pull).1.trans (socket_ingress_timed ran)
  · obtain ⟨⟨_, _, _⟩, pull, ran⟩ := Library.bind_ok_inv ran
    simp only [Std.uncurry_apply_pair] at ran
    exact (pull_phase_timed tcp udp pull).1.trans (socket_ingress_timed ran)

theorem poll_maintenance_timed {before after : iface.InterfaceOf R MB} {timestamp : time.Instant}
    {ss ss' : Socks} (start : StackClockOk before.stack)
    (ran : iface.InterfaceOf.poll_maintenance tcp udp before timestamp ss = ok (after, ss')) :
    PublicTimed before.stack after.stack := by
  rw [poll_maintenance_eq] at ran
  obtain ⟨⟨_, _⟩, advance, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  obtain ⟨s2, routes, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨_, _, _⟩, stages, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  cases Library.ok_inj ran
  exact public_prefix_timed start advance routes (stack_poll_maintenance_now_timed _ stages)

end Calls

end StackGlue.Poll
