import StackProofs.Top.Glue.PollPublicRun
import StackProofs.Effect.Stack.ConfigGen
import StackProofs.Top.Glue.PollPublicPollEquations

/-! # `InterfaceOf.poll_egress` as a public call of its own: its native calls

The user calls it between two polls. It advances the clock, configures the
interface if it was marked, syncs the sockets when their generation differs,
pulls what the layers owe up, runs the egress loop and sweeps TCP. It receives
no frame. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_stack

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "State" => EgressState lm im D TM UM TE UE B G C O U P Rows Addr
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- The native calls on the sockets from the configured interface `cfg` to the
interface and sockets the egress loop starts with. `synced` are the sockets the
first sync left. None of these calls takes the device. -/
inductive StandaloneEgressEntry (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr) (cfg : ifaceOn! lm im) (before : Socks) :
    Socks → ifaceOn! lm im → Socks → Prop where
  /-- The generations agree: no sync. -/
  | matched {final : ifaceOn! lm im} {quiet : Bool} {pulled : Socks}
      (generation : before.config_gen = cfg.stack.config_gen)
      (pull : iface.InterfaceOf.pull_phase lm.mem im.mem tcp udp cfg before = ok (quiet, final, pulled)) :
      StandaloneEgressEntry tcp udp cfg before before final pulled
  | regular {final : ifaceOn! lm im} {quiet : Bool} {synced pulled : Socks}
      (generation : before.config_gen ≠ cfg.stack.config_gen)
      (bootstrap : sockets.upper.SocketSet.has_ipv4_bootstrap tcp udp before = ok false)
      (sync : iface.InterfaceOf.sync_sockets_slow lm.mem im.mem tcp udp cfg before = ok synced)
      (pull : iface.InterfaceOf.pull_phase lm.mem im.mem tcp udp cfg synced = ok (quiet, final, pulled)) :
      StandaloneEgressEntry tcp udp cfg before synced final pulled
  /-- A socket still acquires its IPv4 address. Its mark alone makes the
  generations differ, so the sync runs only when `needs` says so. The mark is
  read again after the pull. -/
  | acquiring {final : ifaceOn! lm im} {needs firstActive quiet active : Bool}
      {synced first pulled last : Socks}
      (generation : before.config_gen ≠ cfg.stack.config_gen)
      (bootstrap : sockets.upper.SocketSet.has_ipv4_bootstrap tcp udp before = ok true)
      (test : facade.needs_config_sync before.config_gen cfg.stack.config_gen = ok needs)
      (sync : (if needs then iface.InterfaceOf.sync_sockets_slow lm.mem im.mem tcp udp cfg before else ok before) = ok synced)
      (refresh : sockets.upper.SocketSet.refresh_ipv4_bootstrap tcp udp synced = ok (firstActive, first))
      (pull : iface.InterfaceOf.pull_phase lm.mem im.mem tcp udp cfg first = ok (quiet, final, pulled))
      (prepare : iface.InterfaceOf.prepare_sockets_bootstrap lm.mem im.mem tcp udp final pulled = ok (active, last)) :
      StandaloneEgressEntry tcp udp cfg before synced final last

/-- One successful native `poll_egress` from `start` to `out`, call by call. The
loop starts at `entry` with the caller's device and ends at `mid`. The sweep
writes TCP only. -/
structure StandaloneEgressRun (driver : device.Device D) (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr) (timestamp : fictionet_core.Time)
    (start : State) (eff : fictionet_core.Time) (timed cfg : ifaceOn! lm im) (synced : Socks)
    (isIp : Bool) (entry mid : State) (changed swept : Bool) (answer : iface.PollResult) (out : State) : Prop where
  advance : iface.InterfaceOf.advance_time lm.mem im.mem start.ifaceState timestamp = ok (eff, timed)
  routes : (if timed.changed then iface.InterfaceOf.routes_due lm.mem im.mem timed else ok timed) = ok cfg
  entered : StandaloneEgressEntry tcp udp cfg (clockedSockets start.sockets timed.stack.last_now timed.clockMicros)
      synced
    entry.ifaceState entry.sockets
  device : entry.dev = start.dev
  medium : Stack.is_ip_medium lm.mem im.mem entry.ifaceState.stack = ok isIp
  /-- UDP is always asked, whatever the pull found. -/
  loop : EgressLoopRun driver eff tcp udp isIp false entry mid false changed
  sweep : sockets.upper.SocketSet.end_egress_poll tcp udp mid.sockets mid.ifaceState.stack.last_now = ok (swept, out.sockets)
  answer : iface.poll_result_of (changed || swept) = ok answer
  final : out = { mid with sockets := out.sockets }

variable (driver : device.Device D)
variable (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)

/-- `ready_egress` is the end of a frame cycle that received nothing. -/
private theorem ready_egress_false (s : ifaceOn! lm im) (now : fictionet_core.Time) (dev : D) (ss : Socks) :
    iface.egress.InterfaceOf.ready_egress false lm.mem im.mem driver tcp udp s now dev ss = (do
      let isIp ← Stack.is_ip_medium lm.mem im.mem s.stack
      iface.InterfaceOf.finish_frame_cycle isIp lm.mem im.mem driver tcp udp s now dev ss false false) := by
  unfold iface.egress.InterfaceOf.ready_egress iface.InterfaceOf.finish_frame_cycle
  simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
  congr 1
  funext isIp
  cases isIp <;>
    (simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_assoc]
     congr 1
     funext looped
     obtain ⟨_, _, _, _⟩ := looped
     simp only [uncurry_apply_pair, Std.bind_ok])

private theorem ready_egress_true (s : ifaceOn! lm im) (now : fictionet_core.Time) (dev : D) (ss : Socks) :
    iface.egress.InterfaceOf.ready_egress true lm.mem im.mem driver tcp udp s now dev ss = (do
      let (_, ss) ← iface.InterfaceOf.prepare_sockets_bootstrap lm.mem im.mem tcp udp s ss
      iface.egress.InterfaceOf.ready_egress false lm.mem im.mem driver tcp udp s now dev ss) := by
  unfold iface.egress.InterfaceOf.ready_egress
  simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok, Std.bind_assoc]
  congr 1
  funext prepared
  obtain ⟨_, set⟩ := prepared
  simp only [uncurry_apply_pair, Std.bind_ok]

private theorem ready_run_iff {s : ifaceOn! lm im} {now : fictionet_core.Time} {dev : D} {ss : Socks}
    {answer : iface.PollResult} {out : State} :
    iface.egress.InterfaceOf.ready_egress false lm.mem im.mem driver tcp udp s now dev ss = ok (answer, out.toTuple) ↔
    ∃ isIp mid changed swept, Stack.is_ip_medium lm.mem im.mem s.stack = ok isIp ∧
      EgressLoopRun driver now tcp udp isIp false ⟨s, dev, ss⟩ mid false changed ∧
      sockets.upper.SocketSet.end_egress_poll tcp udp mid.sockets mid.ifaceState.stack.last_now = ok (swept, out.sockets) ∧
      iface.poll_result_of (changed || swept) = ok answer ∧ out = { mid with sockets := out.sockets } := by
  have whole : ∀ mid : State, (mid.ifaceState = out.ifaceState ∧ mid.dev = out.dev) ↔
      out = { mid with sockets := out.sockets } := fun mid => by
    cases out
    simp only [EgressState.mk.injEq, and_true]
    exact and_congr eq_comm eq_comm
  rw [ready_egress_false]
  constructor
  · intro run
    obtain ⟨isIp, medium, run⟩ := Library.bind_ok_inv run
    obtain ⟨mid, changed, swept, loop, sweep, read, same⟩ :=
      (finish_frame_cycle_iff (start := ⟨s, dev, ss⟩)).mp run
    exact ⟨isIp, mid, changed, swept, medium, loop, sweep, read, (whole mid).mp same⟩
  · rintro ⟨isIp, mid, changed, swept, medium, loop, sweep, read, same⟩
    rw [medium, Std.bind_ok]
    exact (finish_frame_cycle_iff (start := ⟨s, dev, ss⟩)).mpr
      ⟨mid, changed, swept, loop, sweep, read, (whole mid).mpr same⟩

/-- A native `poll_egress` returned `answer` and `out` exactly when these calls
did. -/
theorem standalone_egress_run_iff {start out : State} {timestamp : fictionet_core.Time} {answer : iface.PollResult} :
    iface.egress.InterfaceOf.poll_egress lm.mem im.mem driver tcp udp start.ifaceState timestamp start.dev start.sockets =
      ok (answer, out.toTuple) ↔
    ∃ eff timed cfg synced isIp entry mid changed swept,
      StandaloneEgressRun driver tcp udp timestamp start eff timed cfg synced isIp entry mid changed swept
        answer out := by
  have pulled : ∀ {s : ifaceOn! lm im} {ss : Socks} {eff : fictionet_core.Time},
      (do
        let (_, s, ss) ← iface.InterfaceOf.pull_phase lm.mem im.mem tcp udp s ss
        iface.egress.InterfaceOf.ready_egress false lm.mem im.mem driver tcp udp s eff start.dev ss) = ok (answer, out.toTuple) ↔
      ∃ quiet final ss', iface.InterfaceOf.pull_phase lm.mem im.mem tcp udp s ss = ok (quiet, final, ss') ∧
        iface.egress.InterfaceOf.ready_egress false lm.mem im.mem driver tcp udp final eff start.dev ss' =
          ok (answer, out.toTuple) := by
    intro s ss eff
    constructor
    · intro run
      obtain ⟨⟨quiet, final, ss'⟩, pull, run⟩ := Library.bind_ok_inv run
      exact ⟨quiet, final, ss', pull, run⟩
    · rintro ⟨quiet, final, ss', pull, run⟩
      rw [pull, Std.bind_ok]; exact run
  rw [poll_egress_eq]
  constructor
  · intro run
    obtain ⟨⟨eff, timed⟩, advance, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain ⟨cfg, routes, run⟩ := Library.bind_ok_inv run
    by_cases generation : start.sockets.config_gen = cfg.stack.config_gen
    · simp only [generation, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at run
      obtain ⟨_, final, ss, pull, run⟩ := pulled.mp run
      obtain ⟨isIp, mid, changed, swept, medium, loop, sweep, read, same⟩ := (ready_run_iff driver tcp udp).mp run
      exact ⟨eff, timed, cfg, _, isIp, ⟨final, start.dev, ss⟩, mid, changed, swept,
        ⟨advance, routes, .matched generation pull, rfl, medium, loop, sweep, read, same⟩⟩
    · rw [bne_iff_ne.mpr generation] at run
      simp only [↓reduceIte] at run
      obtain ⟨boot, bootstrap, run⟩ := Library.bind_ok_inv run
      cases boot with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at run
        obtain ⟨synced, sync, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, final, ss, pull, run⟩ := pulled.mp run
        obtain ⟨isIp, mid, changed, swept, medium, loop, sweep, read, same⟩ := (ready_run_iff driver tcp udp).mp run
        exact ⟨eff, timed, cfg, _, isIp, ⟨final, start.dev, ss⟩, mid, changed, swept,
          ⟨advance, routes, .regular generation bootstrap sync pull, rfl, medium, loop, sweep, read, same⟩⟩
      | true =>
        simp only [↓reduceIte] at run
        unfold iface.egress.InterfaceOf.acquisition_egress at run
        obtain ⟨⟨firstActive, first⟩, prepareFirst, run⟩ := Library.bind_ok_inv run
        simp only [uncurry_apply_pair] at run
        obtain ⟨⟨quiet, final, pulledSet⟩, pull, run⟩ := Library.bind_ok_inv run
        simp only [uncurry_apply_pair] at run
        rw [ready_egress_true] at run
        obtain ⟨⟨active, last⟩, prepare, run⟩ := Library.bind_ok_inv run
        simp only [uncurry_apply_pair] at run
        obtain ⟨isIp, mid, changed, swept, medium, loop, sweep, read, same⟩ := (ready_run_iff driver tcp udp).mp run
        unfold iface.InterfaceOf.prepare_sockets_bootstrap at prepareFirst
        rw [StackEffect.config_gen_eq, Std.bind_ok] at prepareFirst
        obtain ⟨needs, test, prepareFirst⟩ := Library.bind_ok_inv prepareFirst
        obtain ⟨synced, sync, refresh⟩ := Library.bind_ok_inv prepareFirst
        exact ⟨eff, timed, cfg, synced, isIp, ⟨final, start.dev, last⟩, mid, changed, swept,
          ⟨advance, routes, .acquiring generation bootstrap test sync refresh pull prepare, rfl, medium, loop,
            sweep, read, same⟩⟩
  · rintro ⟨eff, timed, cfg, synced, isIp, ⟨entryIface, entryDev, entrySet⟩, mid, changed, swept, run⟩
    obtain ⟨advance, routes, entry, device, medium, loop, sweep, read, same⟩ := run
    dsimp only at entry device medium
    subst device
    have ended := (ready_run_iff driver tcp udp).mpr ⟨isIp, mid, changed, swept, medium, loop, sweep, read, same⟩
    rw [advance, Std.bind_ok, uncurry_apply_pair, routes, Std.bind_ok]
    cases entry with
    | matched generation pull =>
      change start.sockets.config_gen = _ at generation
      simp only [generation, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact pulled.mpr ⟨_, _, _, pull, ended⟩
    | regular generation bootstrap sync pull =>
      change start.sockets.config_gen ≠ _ at generation
      simp only [bne_iff_ne.mpr generation, ↓reduceIte, bootstrap, Std.bind_ok, Bool.false_eq_true, sync]
      exact pulled.mpr ⟨_, _, _, pull, ended⟩
    | @acquiring _ _ firstActive _ _ _ first _ _ generation bootstrap test sync refresh pull prepare =>
      change start.sockets.config_gen ≠ _ at generation
      simp only [bne_iff_ne.mpr generation, ↓reduceIte, bootstrap, Std.bind_ok]
      unfold iface.egress.InterfaceOf.acquisition_egress
      have prepared : iface.InterfaceOf.prepare_sockets_bootstrap lm.mem im.mem tcp udp cfg
          (clockedSockets start.sockets timed.stack.last_now timed.clockMicros) = ok (firstActive, first) := by
        unfold iface.InterfaceOf.prepare_sockets_bootstrap
        rw [StackEffect.config_gen_eq, Std.bind_ok, test, Std.bind_ok, sync, Std.bind_ok, refresh]
      rw [prepared, Std.bind_ok, uncurry_apply_pair, pull, Std.bind_ok, uncurry_apply_pair, uncurry_apply_pair,
        ready_egress_true, prepare, Std.bind_ok, uncurry_apply_pair]
      exact ended

#print axioms standalone_egress_run_iff

end StackGlue.Poll
