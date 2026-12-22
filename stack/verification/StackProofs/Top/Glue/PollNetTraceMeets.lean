import StackProofs.Top.Glue.PollNetTrace
import StackProofs.Top.Glue.PollPublicPollJoinRoutesLower

/-! # Each run of the network meets the layer forms as they stand

Over the join that runs (`Net::poll` and the other public calls of the stack), from
`public_net_trace_correspondence`, with each layer's relation named. Each layer's state is at a
log its form allows, and what crossed between the layers is one run. The name `net_runs_rfc` is
kept for the theorem over layer forms that say what the RFCs say.

NOT A PROOF THAT THE STACK FOLLOWS THE RFCS. What this theorem says is no more than what each
layer's form says, and the forms leave this open today (22 December 2026):

* IP (`IpLayerTop.ipNativeRoutedRfc`, in the IP layer but not its pinned form). Its rules
  allow: an owed message leaving to any next hop (against RFC 1122 3.3.1); one link report giving
  the host any IPv6 addresses and router (against RFC 4862 5.4.5); addresses, routes and the
  router changing in the log with no call by the user; a send through the default router though a
  static route matches; every destination read as on-link; a Redirect in force not seen. A refused
  configure and `Stack::set_loopback` have no event.
* Link (`StackGlue.Poll.linkConfigRfc`, a form written beside the stack proofs, not Link's pinned
  one). Its rules allow: a second ARP request 1 ms after a change of the IPv4 broadcasts (against
  RFC 1122 2.3.2.1; the native code does it); a taught pair with a broadcast or group address
  (RFC 1122 3.3.6); sending and receiving hardware addresses that differ. The relation is of the
  link with no receive limit: a frame past the limit is an observation of the device only and no
  event of Link's log.
* UDP (`retainedUdpForm`, beside the stack proofs, not UDP's pinned form): no event has a time.
* TCP: `openResolutionFormWithSettle`, in the TCP layer.
* Settings: no clause says which setting events a call logs. Setting events cross no side of a
  layer, so `Kept` does not see them: the text does not exclude a poll that logs "the address
  changed".
* The first model's Link, TCP and UDP logs and its layer configurations are tied to the
  constructor's arguments by nothing.
* Time: no layer is shown on time. Reads: a read call's answer is tied to no log. `poll_at`'s
  answer is tied to no log. The socket tables have no form.

-/

open Aeneas Aeneas.Std Result fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- Each layer of `state` at its log in `m`. Link reads no frame past the receive limit, so
its relation is of the link without one. The stack moves Link's clock at Link's next call:
between calls Link is at its log either as it stands or with its clock at the later time `t`. -/
structure LayersMeet (p : PublicProfile) (state : p.State) (m : PublicModel p) : Prop where
  link : ∃ link, (link = (unlimitedStack state.ifaceState.stack).link ∨
        ∃ t, link = m.base.linkClock.atTarget (unlimitedStack state.ifaceState.stack).link t ∧
          (unlimitedStack state.ifaceState.stack).link.now.val ≤ t.val) ∧
      m.base.link.Rel₁ link m.linkLog m.linkEvents
  linkKept : Kept m.base.link.r₁ _root_.Link.Calls.linkReading m.linkLog m.linkEvents
  ip : IpNativeUnifiedRel m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart state.ifaceState.stack.ip
    m.ipLog m.ipEvents
  tcp : PublicTcpReached p state.sockets.tcp m
  udp : PublicUdpReached p state.sockets m
  crossed : PublicCrossed p m

theorem LayersMeet.of_reached {state : p.State} {m : PublicModel p} (reached : PublicReached p state m) :
    LayersMeet p state m := by
  refine ⟨?_, reached.lower.lower.kept.1, reached.lower.lower.ip, reached.tcp, reached.udp, reached.crossed⟩
  rcases reached.lower.lower with staged | aligned
  · exact ⟨_, .inr ⟨_, rfl, m.base.linkClock.clock_le staged.link⟩, m.base.linkClock.at_target staged.link⟩
  · exact ⟨_, .inl rfl, aligned.link⟩

/-- A network made by the constructors, after any sequence of public calls: the four layers
are at logs their forms allow, before and after, the logs after are those before with what the
calls showed, in order, and what crossed between the layers is one run. -/
theorem public_net_meets_layer_forms (p : PublicProfile) {initial final : p.State} (start : PublicNetStart p initial)
    (calls : PublicTrace p initial final) :
    ∃ first last seen, p.InitialModel start first ∧ LayersMeet p initial first ∧
      PublicReplay p calls first last seen ∧ first.Follows seen last ∧ LayersMeet p final last := by
  obtain ⟨first, last, seen, _, _, fresh, reached, replay, done, _⟩ := public_net_trace_correspondence p start calls
  exact ⟨first, last, seen, fresh, .of_reached reached, replay, replay.follows, .of_reached done⟩

end StackGlue.Poll
