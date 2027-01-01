import NetProofs.Lemmas.Calls.Base
import StackProofs.Top.Glue.PollNetTrace
import StackProofs.Top.Glue.PollPublicClockContextObservationsWakeReached
import UdpLayer.Top.Wake

/-! # When the network next needs a poll

`Net::poll_at` answers "when the network next needs a poll, `None` for never", and
`Net::poll_delay` how long that is from now. `WakesMeet` says, for every network the
constructors make and every state its public calls reach, asked at any time:

* both calls answer (they give no network back, so they leave it as it was);
* the time is before each deadline of Link, IP and TCP: the first time by which the layer
  must act for its log to meet its RFC. When that has passed, it is the time counted from;
* while UDP holds a datagram it may send, it is the time counted from: at once;
* it is not earlier than the first of the four layers' own wake times, `None` when none has
  one, and the delay is the time from now to it.

The last clause measures the answer by the layers' own `wake`: no RFC says when a host may
sleep. `PublicReached` ties the logs to the state. The other clauses name no function of the
stack.

What it does not say: anything of a deadline a log has missed already; when a datagram UDP
has deferred is due; that a layer's own wake time is not too early (no RFC form bounds it
from below); that the stack acts when polled in time.

It is a definition over the two calls, so that wrong ones are another instance. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls
open StackGlue.Poll NetCalls
open IpLayerTop UdpLayerTop

set_option autoImplicit false

namespace NetAccept

/-- The two calls. -/
structure Wakes where
  pollAt : ∀ p : PublicProfile, NetOf p → fictionet_core.Time → Result (Option fictionet_core.Time)
  pollDelay : ∀ p : PublicProfile, NetOf p → fictionet_core.Time → Result (Option core.time.Duration)

/-- The ones that run. -/
def nativeWakes : Wakes where
  pollAt p n now := fictionet_net.net.Net.poll_at p.tcp p.udp p.link.mem p.ip.mem n now
  pollDelay p n now := fictionet_net.net.Net.poll_delay p.tcp p.udp p.link.mem p.ip.mem n now

/-- `t` milliseconds is a deadline of the layer: its log can still meet the RFC by what the
layer does before `t`, and no longer by what it does from `t` on. -/
def Deadline {E B U W D : Type} (r : Rfc E B U W D) (log : List E) (t : Nat) : Prop :=
  r.Recoverable log (r.latest log) ∧ ¬ r.Recoverable log t

/-- `answer` is before `t` milliseconds, or, when `t` has passed at the time `from_`
(microseconds), it is `from_`. -/
def Before (from_ : Int) (answer : Option fictionet_core.Time) (t : Nat) : Prop :=
  ∃ due, answer = some due ∧
    if from_ < (t : Int) * 1000 then due.micros.val < (t : Int) * 1000 else due.micros.val = from_

/-- What the two calls answer at `state`, whose layers are at their logs in `m`. -/
structure InTime (p : PublicProfile) (state : p.State) (m : PublicModel p) (asked : fictionet_core.Time)
    (due : Option fictionet_core.Time) (delay : Option core.time.Duration) : Prop where
  link : ∀ t, Deadline m.base.link.r₁ m.linkLog t →
    Before (readMicros state.ifaceState.stack.last_now asked) due t
  /-- IP's rules, with what the stack keeps of RFC 6864 4.3 in place of the rule it breaks (`StackAccept.ipRules`). -/
  ip : ∀ t, Deadline (ipRoutedExceptIds4 FictionetSpec.Ip.Ipv4IdentificationUniqueEach
      (FictionetSpec.Ip.Ipv4IdentificationCounted
        (EndpointsProofs.ipv4IdCounter (EndpointsProofs.foldKey m.base.ipCfg.ipv4_id_key) 64))
      m.base.ipCfg [] [] [] publicInitialSix) m.ipLog t →
    Before (readMicros state.ifaceState.stack.last_now asked) due t
  tcp : ∀ t, Deadline (TcpLayerTopJoin.openResolutionFormWithSettle m.base.tcpCfg m.base.mtu m.base.tcpKey
      m.base.cookieKey) m.tcpLog t → Before (readMicros state.ifaceState.stack.last_now asked) due t
  udp : ∀ i sock, UdpLayerSim.BusyRow p.udp.fictionet_layer_udpmemoryMemoryInst state.sockets.udp.udp.rows
      m.udpRows i sock →
    sock.waiting.val < sock.tx.len.val →
    ∃ at_, due = some at_ ∧ at_.micros.val = readMicros state.ifaceState.stack.last_now asked
  notEarly : ∃ wake, PublicWakeSelected p.tcp p.udp state.ifaceState state.sockets wake ∧
    PublicWakeAnswer state.ifaceState.stack.last_now asked wake due delay

/-- The statement, for the calls `wakes`. -/
def WakesMeet (wakes : Wakes) : Prop :=
  ∀ (p : PublicProfile) {initial : p.State} (n : NetOf p) (dev : p.D), PublicNetStart p initial →
    PublicTrace p initial (stateOf n dev) → ∀ m, PublicReached p (stateOf n dev) m → ∀ asked : fictionet_core.Time,
      ∃ due delay, wakes.pollAt p n asked = ok due ∧ wakes.pollDelay p n asked = ok delay ∧
        InTime p (stateOf n dev) m asked due delay

/-- The calls that run. -/
def WakesAreInTime : Prop := WakesMeet nativeWakes

end NetAccept
