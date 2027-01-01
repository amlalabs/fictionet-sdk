import StackProofs.Top.Glue.PollPublicRun
import StackProofs.Effect.Stack.ConfigGen
import StackProofs.Effect.Stack.LastNow
import StackProofs.Top.Glue.PollPublicPollEquations

/-! # `InterfaceOf.poll_ingress_single` as a public call of its own

The user calls it between two polls. It advances the clock, configures the
interface if it was marked, syncs the sockets when their generation differs and
pulls what the layers owe up. All of that happens before it asks the device, and
stays when the device has no frame. Then it takes at most one frame, and ends the poll
with or without one. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {D TM UM TE UE B G C O U P Rows Addr : Type}
local notation "State" => EgressState lm im D TM UM TE UE B G C O U P Rows Addr
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- The native calls from the configured interface `cfg` to the interface and
sockets with which the device is asked. The indices are whether the acquiring
path ran, and what its second preparation answered. -/
inductive IngressSingleEntry (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr) (cfg : ifaceOn! lm im) (before : Socks) :
    Bool → Bool → ifaceOn! lm im → Socks → Prop where
  /-- The generations agree: no sync. -/
  | matched {ready : ifaceOn! lm im} {quiet : Bool} {pulled : Socks}
      (generation : before.config_gen = cfg.stack.config_gen)
      (pull : iface.InterfaceOf.pull_phase lm.mem im.mem tcp udp cfg before = ok (quiet, ready, pulled)) :
      IngressSingleEntry tcp udp cfg before false false ready pulled
  | regular {ready : ifaceOn! lm im} {quiet : Bool} {synced pulled : Socks}
      (generation : before.config_gen ≠ cfg.stack.config_gen)
      (bootstrap : sockets.upper.SocketSet.has_ipv4_bootstrap tcp udp before = ok false)
      (sync : iface.InterfaceOf.sync_sockets_slow lm.mem im.mem tcp udp cfg before = ok synced)
      (pull : iface.InterfaceOf.pull_phase lm.mem im.mem tcp udp cfg synced = ok (quiet, ready, pulled)) :
      IngressSingleEntry tcp udp cfg before false false ready pulled
  /-- A socket still acquires its IPv4 address. The sockets are prepared twice,
  and the pull runs between the two. -/
  | acquiring {ready : ifaceOn! lm im} {firstActive quiet active : Bool} {first pulled waiting : Socks}
      (generation : before.config_gen ≠ cfg.stack.config_gen)
      (bootstrap : sockets.upper.SocketSet.has_ipv4_bootstrap tcp udp before = ok true)
      (prepare : iface.InterfaceOf.prepare_sockets_bootstrap lm.mem im.mem tcp udp cfg before = ok (firstActive, first))
      (pull : iface.InterfaceOf.pull_phase lm.mem im.mem tcp udp cfg first = ok (quiet, ready, pulled))
      (again : iface.InterfaceOf.prepare_sockets_bootstrap lm.mem im.mem tcp udp ready pulled = ok (active, waiting)) :
      IngressSingleEntry tcp udp cfg before true active ready waiting

/-- The single native `Device.receive` and what followed it. A frame is released after
its delivery and before the pull. The poll ends by `finish_poll` with or without one.
Without one the answer cannot tell that a socket changed, so the mark keeps it. -/
inductive IngressSingleReceive (driver : device.Device D) (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr) (acquiring active : Bool) (eff : fictionet_core.Time) (ready : State) :
    Option (Slice U8) → iface.PollIngressSingleResult → State → Prop where
  | empty {dev : D} {last : Socks} {swept : Bool} {rxBefore rxAfter : Usize}
      (receive : driver.receive ready.dev eff = ok (none, dev))
      (total : sockets.udp.UdpSockets.rx_total udp ready.sockets.udp = ok rxBefore)
      (finish : sockets.upper.SocketSet.finish_poll tcp udp ready.sockets ready.ifaceState.stack.last_now =
        ok (swept, last))
      (totalAfter : sockets.udp.UdpSockets.rx_total udp last.udp = ok rxAfter) :
      IngressSingleReceive driver tcp udp acquiring active eff ready none .None
        ⟨ready.ifaceState, dev, { last with arrived_changed := swept || rxAfter != rxBefore }⟩
  | frame {frame : Slice U8} {dev released : D} {entered delivered cleared : stackOn! lm im}
      {final : ifaceOn! lm im} {arrived pulled last : Socks} {quiet swept : Bool} {rxBefore rxAfter : Usize}
      (receive : driver.receive ready.dev eff = ok (some frame, dev))
      (total : sockets.udp.UdpSockets.rx_total udp ready.sockets.udp = ok rxBefore)
      (enter : (if acquiring then Stack.set_acquiring4 lm.mem im.mem ready.ifaceState.stack active
        else ok ready.ifaceState.stack) = ok entered)
      (deliver : Stack.deliver_frame lm.mem im.mem (socketUpper tcp udp) entered ready.sockets frame = ok (delivered, arrived))
      (leave : (if acquiring then Stack.set_acquiring4 lm.mem im.mem delivered false else ok delivered) = ok cleared)
      (release : driver.release dev = ok released)
      (pull : iface.InterfaceOf.pull_phase lm.mem im.mem tcp udp { ready.ifaceState with stack := cleared } arrived =
        ok (quiet, final, pulled))
      (finish : sockets.upper.SocketSet.finish_poll tcp udp pulled final.stack.last_now = ok (swept, last))
      (totalAfter : sockets.udp.UdpSockets.rx_total udp last.udp = ok rxAfter) :
      IngressSingleReceive driver tcp udp acquiring active eff ready (some frame)
        (if swept || rxAfter != rxBefore then .SocketStateChanged else .PacketProcessed)
        ⟨final, released, last⟩

/-- One successful native `poll_ingress_single` from `start` to `out`. The device
is asked in the state `ready`, with the device the caller gave. The sockets go on
with the TCP table's clock at the stack's after `advance`. -/
structure IngressSingleRun (driver : device.Device D) (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr) (timestamp : fictionet_core.Time) (start : State)
    (eff : fictionet_core.Time) (timed cfg : ifaceOn! lm im) (acquiring active : Bool) (ready : State)
    (frame : Option (Slice U8)) (answer : iface.PollIngressSingleResult) (out : State) : Prop where
  advance : iface.InterfaceOf.advance_time lm.mem im.mem start.ifaceState timestamp = ok (eff, timed)
  routes : (if timed.changed then iface.InterfaceOf.routes_due lm.mem im.mem timed else ok timed) = ok cfg
  entry : IngressSingleEntry tcp udp cfg (clockedSockets start.sockets timed.stack.last_now timed.clockMicros)
      acquiring active
    ready.ifaceState ready.sockets
  device : ready.dev = start.dev
  receive : IngressSingleReceive driver tcp udp acquiring active eff ready frame answer out

variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

/-- The native `socket_ingress`, which prepares the sockets itself on the acquiring path. -/
private theorem socket_ingress_iff {acquiring : Bool} {s : ifaceOn! lm im} {eff : fictionet_core.Time} {dev : D}
    {set : Socks} {answer : iface.PollIngressSingleResult} {out : State} :
    iface.ingress.InterfaceOf.socket_ingress acquiring lm.mem im.mem driver tcp udp s eff dev set = ok (answer, out.toTuple) ↔
    ∃ active waiting frame,
      (if acquiring then iface.InterfaceOf.prepare_sockets_bootstrap lm.mem im.mem tcp udp s set else ok (false, set)) =
        ok (active, waiting) ∧
      IngressSingleReceive driver tcp udp acquiring active eff ⟨s, dev, waiting⟩ frame answer out := by
  unfold iface.ingress.InterfaceOf.socket_ingress iface.ingress.InterfaceOf.receive_frame
  constructor
  · intro run
    obtain ⟨⟨waiting, active⟩, prepare, run⟩ := Library.bind_ok_inv run
    obtain ⟨before, total, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨received, final, released, settled⟩, taken, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, clock, run⟩ := Library.bind_ok_inv run
    obtain rfl := Library.ok_inj clock
    obtain ⟨⟨swept, last⟩, finish, run⟩ := Library.bind_ok_inv run
    obtain ⟨after, totalAfter, ended⟩ := Library.bind_ok_inv run
    obtain ⟨⟨frame, dev₁⟩, receive, taken⟩ := Library.bind_ok_inv taken
    refine ⟨active, waiting, frame, ?_, ?_⟩
    · cases acquiring with
      | true =>
        simp only [↓reduceIte] at prepare ⊢
        obtain ⟨⟨_, _⟩, ran, same_⟩ := Library.bind_ok_inv prepare
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj same_
        exact ran
      | false => obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj prepare; rfl
    cases frame with
    | none =>
      cases Library.ok_inj taken
      obtain ⟨rfl, same_⟩ := Library.ok_pair_inj ended
      cases out
      cases same_
      exact .empty receive total finish totalAfter
    | some frame =>
      obtain ⟨⟨cleared, arrived⟩, deliver, taken⟩ := Library.bind_ok_inv taken
      obtain ⟨_, release, taken⟩ := Library.bind_ok_inv taken
      obtain ⟨⟨_, _, _⟩, pull, taken⟩ := Library.bind_ok_inv taken
      cases Library.ok_inj taken
      simp only [↓reduceIte] at ended
      obtain ⟨entered, delivered, enter, deliver, leave⟩ : ∃ entered delivered,
          (if acquiring then Stack.set_acquiring4 lm.mem im.mem s.stack active else ok s.stack) = ok entered ∧
          Stack.deliver_frame lm.mem im.mem (socketUpper tcp udp) entered waiting frame =
            ok (delivered, arrived) ∧
          (if acquiring then Stack.set_acquiring4 lm.mem im.mem delivered false else ok delivered) = ok cleared := by
        cases acquiring with
        | true =>
          simp only [↓reduceIte] at deliver
          obtain ⟨_, enter, rest⟩ := Library.bind_ok_inv deliver
          obtain ⟨⟨_, _⟩, delivered, rest⟩ := Library.bind_ok_inv rest
          obtain ⟨_, leave, same_⟩ := Library.bind_ok_inv rest
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj same_
          exact ⟨_, _, enter, delivered, leave⟩
        | false => exact ⟨_, _, rfl, deliver, rfl⟩
      have receipt := IngressSingleReceive.frame (tcp := tcp) (udp := udp) (ready := ⟨s, dev, waiting⟩) receive total
        enter deliver leave release pull finish totalAfter
      split at ended <;> rename_i moved <;> obtain ⟨rfl, same_⟩ := Library.ok_pair_inj ended <;>
        obtain rfl : out = ⟨final, released, last⟩ := by
          cases out; simpa only [EgressState.toTuple, Prod.mk.injEq, EgressState.mk.injEq, eq_comm] using same_
      · rwa [ite_eq_left moved] at receipt
      · rwa [ite_eq_right moved] at receipt
  · rintro ⟨active, waiting, frame, prepare, receive⟩
    have prepare : (if acquiring then do
          let (active, waiting) ← iface.InterfaceOf.prepare_sockets_bootstrap lm.mem im.mem tcp udp s set
          ok (waiting, active) else ok (set, false)) = ok (waiting, active) := by
      cases acquiring with
      | true => simp only [↓reduceIte] at prepare ⊢; simp only [prepare, Std.bind_ok, Std.uncurry_apply_pair]
      | false => obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj prepare; rfl
    rw [prepare]
    cases receive with
    | empty receive total finish totalAfter =>
      dsimp only at receive total finish
      simp only [Std.bind_ok, Std.uncurry_apply_pair, receive, total, StackEffect.last_now_eq, finish, totalAfter]
      rfl
    | frame receive total enter deliver leave release pull finish totalAfter =>
      dsimp only at receive total enter deliver pull
      simp only [Std.bind_ok, Std.uncurry_apply_pair, receive, total]
      cases acquiring with
      | true =>
        simp only [↓reduceIte] at enter leave ⊢
        simp only [enter, deliver, leave, release, pull, finish, totalAfter, Std.bind_ok, Std.uncurry_apply_pair,
          StackEffect.last_now_eq, ↓reduceIte]
        split <;> rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at enter leave ⊢
        obtain rfl := Library.ok_inj enter
        obtain rfl := Library.ok_inj leave
        simp only [deliver, release, pull, finish, totalAfter, Std.bind_ok, Std.uncurry_apply_pair,
          StackEffect.last_now_eq, ↓reduceIte]
        split <;> rfl

/-- A native `poll_ingress_single` returned `answer` and `out` exactly when these
calls did. -/
theorem ingress_single_run_iff {start out : State} {timestamp : fictionet_core.Time}
    {answer : iface.PollIngressSingleResult} :
    iface.ingress.InterfaceOf.poll_ingress_single lm.mem im.mem driver tcp udp start.ifaceState timestamp start.dev start.sockets =
      ok (answer, out.toTuple) ↔
    ∃ eff timed cfg acquiring active ready frame,
      IngressSingleRun driver tcp udp timestamp start eff timed cfg acquiring active ready frame answer out := by
  rw [poll_ingress_single_eq]
  constructor
  · intro run
    obtain ⟨⟨eff, timed⟩, advance, run⟩ := Library.bind_ok_inv run
    obtain ⟨cfg, routes, run⟩ := Library.bind_ok_inv run
    split at run
    · rename_i differ
      have differ : start.sockets.config_gen ≠ cfg.stack.config_gen := by simpa using differ
      obtain ⟨bootstrap, has, run⟩ := Library.bind_ok_inv run
      cases bootstrap with
      | true =>
        simp only [↓reduceIte] at run
        unfold iface.ingress.InterfaceOf.acquisition_ingress at run
        obtain ⟨⟨_, _⟩, prepare, run⟩ := Library.bind_ok_inv run
        obtain ⟨⟨_, _, _⟩, pull, run⟩ := Library.bind_ok_inv run
        obtain ⟨active, waiting, frame, again, receive⟩ := socket_ingress_iff.mp run
        simp only [↓reduceIte] at again
        exact ⟨eff, timed, cfg, true, active, ⟨_, _, _⟩, frame,
          ⟨advance, routes, .acquiring differ has prepare pull again, rfl, receive⟩⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at run
        obtain ⟨_, sync, run⟩ := Library.bind_ok_inv run
        obtain ⟨⟨_, _, _⟩, pull, run⟩ := Library.bind_ok_inv run
        obtain ⟨active, waiting, frame, again, receive⟩ := socket_ingress_iff.mp run
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj again
        exact ⟨eff, timed, cfg, false, false, ⟨_, _, _⟩, frame,
          ⟨advance, routes, .regular differ has sync pull, rfl, receive⟩⟩
    · rename_i same_
      have same_ : start.sockets.config_gen = cfg.stack.config_gen := by
        simpa only [bne_iff_ne, ne_eq, not_not] using same_
      obtain ⟨⟨_, _, _⟩, pull, run⟩ := Library.bind_ok_inv run
      obtain ⟨active, waiting, frame, again, receive⟩ := socket_ingress_iff.mp run
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj again
      exact ⟨eff, timed, cfg, false, false, ⟨_, _, _⟩, frame, ⟨advance, routes, .matched same_ pull, rfl, receive⟩⟩
  · rintro ⟨eff, timed, cfg, acquiring, active, ⟨ready, dev, waiting⟩, frame, run⟩
    obtain ⟨advance, routes, entry, device, receive⟩ := run
    dsimp only at entry device
    subst device
    simp only [advance, Std.bind_ok, Std.uncurry_apply_pair, routes]
    cases entry with
    | matched generation pull =>
      change start.sockets.config_gen = _ at generation
      simp only [generation, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, pull, Std.bind_ok,
        Std.uncurry_apply_pair]
      exact socket_ingress_iff.mpr ⟨_, _, _, rfl, receive⟩
    | regular generation bootstrap sync pull =>
      change start.sockets.config_gen ≠ _ at generation
      simp only [bne_iff_ne.mpr generation, ↓reduceIte, bootstrap, Bool.false_eq_true, sync, pull, Std.bind_ok,
        Std.uncurry_apply_pair]
      exact socket_ingress_iff.mpr ⟨_, _, _, rfl, receive⟩
    | acquiring generation bootstrap prepare pull again =>
      change start.sockets.config_gen ≠ _ at generation
      unfold iface.ingress.InterfaceOf.acquisition_ingress
      simp only [bne_iff_ne.mpr generation, ↓reduceIte, bootstrap, prepare, pull, Std.bind_ok, Std.uncurry_apply_pair]
      exact socket_ingress_iff.mpr ⟨_, _, _, again, receive⟩

/-- `None` is the answer exactly when the device had no frame. The interface is then
the one the calls before the device left. -/
theorem IngressSingleReceive.none_iff {acquiring active : Bool} {eff : fictionet_core.Time} {ready out : State}
    {frame : Option (Slice U8)} {answer : iface.PollIngressSingleResult}
    (run : IngressSingleReceive driver tcp udp acquiring active eff ready frame answer out) :
    (answer = .None ↔ frame = none) ∧
    (frame = none → out.ifaceState = ready.ifaceState ∧ driver.receive ready.dev eff = ok (none, out.dev)) := by
  cases run with
  | empty receive => exact ⟨by simp, fun _ => ⟨rfl, receive⟩⟩
  | frame => exact ⟨⟨fun answered => by (split at answered <;> cases answered), nofun⟩, nofun⟩

#print axioms ingress_single_run_iff
#print axioms IngressSingleReceive.none_iff

end StackGlue.Poll
