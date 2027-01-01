import StackProofs.Top.Glue.PollNetTraceIpEgress
import StackProofs.Top.Glue.PollInitialIface

/-! # The steps of each public poll that can call IP

Each list is of one native run from its first call to its last: the configure an interface
owes, the pulls, the frames, and the egress loop. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable (p : PublicProfile)

local notation "Steps" => List (IpStepMade p.ip p.TransportTurn)

/-- The branch a poll takes, by its own two tests on the sockets it was given: the same
generation, then whether a socket acquires its address. With it the sockets at the first native
step that can call IP after the configure. A poll gives it the sockets with the TCP table's clock
moved to the stack's. -/
inductive EntrySockets (cfg : p.Iface) (before : p.Sockets) : Bool → p.Sockets → Prop
  | matched (generation : before.config_gen = cfg.stack.config_gen) : EntrySockets cfg before false before
  | regular {synced : p.Sockets} (generation : before.config_gen ≠ cfg.stack.config_gen)
      (bootstrap : sockets.upper.SocketSet.has_ipv4_bootstrap p.tcp p.udp before = ok false)
      (sync : iface.InterfaceOf.sync_sockets_slow p.link.mem p.ip.mem p.tcp p.udp cfg before = ok synced) :
      EntrySockets cfg before false synced
  | acquiring {active : Bool} {first : p.Sockets} (generation : before.config_gen ≠ cfg.stack.config_gen)
      (bootstrap : sockets.upper.SocketSet.has_ipv4_bootstrap p.tcp p.udp before = ok true)
      (prepare : iface.InterfaceOf.prepare_sockets_bootstrap p.link.mem p.ip.mem p.tcp p.udp cfg before = ok (active, first)) :
      EntrySockets cfg before true first

/-- `poll` from there to the egress loop, on the branch it took, with the very state and answers
the loop starts from. While a socket acquires its address, IP is told so for the frames,
between two pulls. -/
inductive ReceiveSteps (cfg : p.Iface) (eff : fictionet_core.Time) (dev : p.D) (first : p.Sockets) :
    Bool → PollEgressInput p.link p.ip p.D p.TM p.UM p.TE p.UE p.B p.G p.C p.O p.U p.P p.Rows p.Addr → Steps → Prop
  | regular {isIp beforeQuiet received quiet : Bool} {ready final : p.Iface} {pulled0 last : p.Sockets}
      {rx : p.State} {before frames pull : Steps}
      (medium : Stack.is_ip_medium p.link.mem p.ip.mem cfg.stack = ok isIp)
      (firstPull : iface.InterfaceOf.pull_phase p.link.mem p.ip.mem p.tcp p.udp cfg first = ok (beforeQuiet, ready, pulled0))
      (first_ : PullSteps p cfg.stack first before)
      (ran : iface.ingress.InterfaceOf.receive_frames isIp false p.link.mem p.ip.mem p.driver p.tcp p.udp ready eff dev pulled0 =
        ok (received, rx.toTuple))
      (taken : FrameSteps p isIp false eff ⟨ready, dev, pulled0⟩ frames)
      (pulled : iface.InterfaceOf.pull_phase p.link.mem p.ip.mem p.tcp p.udp rx.ifaceState rx.sockets = ok (quiet, final, last))
      (pull_ : PullSteps p rx.ifaceState.stack rx.sockets pull) :
      ReceiveSteps cfg eff dev first false ⟨⟨final, rx.dev, last⟩, eff, isIp, received, quiet⟩
        (before ++ frames ++ pull)
  | acquiring {active quiet received after_ isIp : Bool} {pulled waiting last : p.Sockets} {ready final : p.Iface}
      {open_ closed : stackOn! p.link p.ip} {rx : p.State} {before frames after : Steps}
      (firstPull : iface.InterfaceOf.pull_phase p.link.mem p.ip.mem p.tcp p.udp cfg first = ok (quiet, ready, pulled))
      (first_ : PullSteps p cfg.stack first before)
      (prepare : iface.InterfaceOf.prepare_sockets_bootstrap p.link.mem p.ip.mem p.tcp p.udp ready pulled = ok (active, waiting))
      (enter : Stack.set_acquiring4 p.link.mem p.ip.mem ready.stack active = ok open_)
      (ran : iface.ingress.InterfaceOf.receive_frames false true p.link.mem p.ip.mem p.driver p.tcp p.udp { ready with stack := open_ }
        eff dev waiting = ok (received, rx.toTuple))
      (taken : FrameSteps p false true eff ⟨{ ready with stack := open_ }, dev, waiting⟩ frames)
      (leave : Stack.set_acquiring4 p.link.mem p.ip.mem rx.ifaceState.stack false = ok closed)
      (lastPull : iface.InterfaceOf.pull_phase p.link.mem p.ip.mem p.tcp p.udp { rx.ifaceState with stack := closed } rx.sockets =
        ok (after_, final, last))
      (last_ : PullSteps p closed rx.sockets after) (medium : Stack.is_ip_medium p.link.mem p.ip.mem final.stack = ok isIp) :
      ReceiveSteps cfg eff dev first true ⟨⟨final, rx.dev, last⟩, eff, isIp, received, false⟩
        (before ++ acquiringStep p active ready.stack open_ :: frames ++
          acquiringStep p false rx.ifaceState.stack closed :: after)

/-- `poll`. -/
def PollSteps (start : p.State) (timestamp : fictionet_core.Time) (steps : Steps) : Prop :=
  ∃ eff timed cfg acquiring first input routes receive egress,
    iface.InterfaceOf.advance_time p.link.mem p.ip.mem start.ifaceState timestamp = ok (eff, timed) ∧
    (if timed.changed then iface.InterfaceOf.routes_due p.link.mem p.ip.mem timed else ok timed) = ok cfg ∧
    EntrySockets p cfg (clockedSockets start.sockets timed.stack.last_now timed.clockMicros) acquiring first ∧
    pollBeforeEgress p.driver p.tcp p.udp start timestamp = ok input ∧
    RoutesSteps p timed cfg routes ∧ ReceiveSteps p cfg eff start.dev first acquiring input receive ∧
    EgressSteps p input.isIp input.udpEmpty input.now input.state input.received egress ∧
    steps = routes ++ receive ++ egress

/-- `poll_egress`. -/
def PollEgressSteps (start : p.State) (timestamp : fictionet_core.Time) (steps : Steps) : Prop :=
  ∃ eff timed cfg synced isIp entry mid changed swept answer out acquiring first routes pull egress,
    StandaloneEgressRun p.driver p.tcp p.udp timestamp start eff timed cfg synced isIp entry mid changed swept answer
      out ∧
    EntrySockets p cfg (clockedSockets start.sockets timed.stack.last_now timed.clockMicros) acquiring first ∧
    RoutesSteps p timed cfg routes ∧ PullSteps p cfg.stack first pull ∧ EgressSteps p isIp false eff entry false egress ∧
    steps = routes ++ pull ++ egress

/-- The one frame of `poll_ingress_single`, and the pull after it. -/
inductive SingleFrameSteps (acquiring active : Bool) (eff : fictionet_core.Time) (ready : p.State) : Steps → Prop
  | empty {dev : p.D} (receive : p.driver.receive ready.dev eff = ok (none, dev)) :
      SingleFrameSteps acquiring active eff ready []
  | frame {frame : Slice U8} {lent : p.D} {entered delivered cleared : stackOn! p.link p.ip} {arrived : p.Sockets}
      {calls : List (IpCallAt p.ip)} {pull : Steps}
      (receive : p.driver.receive ready.dev eff = ok (some frame, lent))
      (enter : (if acquiring then Stack.set_acquiring4 p.link.mem p.ip.mem ready.ifaceState.stack active
        else ok ready.ifaceState.stack) = ok entered)
      (made : frameCalls (socketUpper p.tcp p.udp) entered ready.sockets frame =
        ok calls)
      (deliver : Stack.deliver_frame p.link.mem p.ip.mem (socketUpper p.tcp p.udp) entered ready.sockets
        frame = ok (delivered, arrived))
      (leave : (if acquiring then Stack.set_acquiring4 p.link.mem p.ip.mem delivered false else ok delivered) = ok cleared)
      (pulled : PullSteps p cleared arrived pull) :
      SingleFrameSteps acquiring active eff ready
        ((if acquiring then [acquiringStep p active ready.ifaceState.stack entered] else []) ++
          ⟨.frame frame ⟨{ ready.ifaceState with stack := entered }, ready.sockets, { ready.ifaceState with stack := delivered },
              arrived⟩,
            calls⟩ ::
          (if acquiring then [acquiringStep p false delivered cleared] else []) ++ pull)

/-- `poll_ingress_single`. -/
def PollIngressSingleSteps (start : p.State) (timestamp : fictionet_core.Time) (steps : Steps) : Prop :=
  ∃ eff timed cfg acquiring active ready frame answer out first routes pull single,
    IngressSingleRun p.driver p.tcp p.udp timestamp start eff timed cfg acquiring active ready frame answer out ∧
    EntrySockets p cfg (clockedSockets start.sockets timed.stack.last_now timed.clockMicros) acquiring first ∧
    RoutesSteps p timed cfg routes ∧ PullSteps p cfg.stack first pull ∧ SingleFrameSteps p acquiring active eff ready single ∧
    steps = routes ++ pull ++ single

/-- `tell_ip_addrs`: the pull of every poll, with the sockets synced before it. -/
def TellSteps (start : p.Iface) (sockets_ : p.Sockets) (steps : Steps) : Prop :=
  ∃ synced, iface.InterfaceOf.sync_sockets p.link.mem p.ip.mem p.tcp p.udp start
      (clockedSockets sockets_ start.stack.last_now start.clockMicros) = ok synced ∧
    PullSteps p start.stack synced steps

end StackGlue.Poll
