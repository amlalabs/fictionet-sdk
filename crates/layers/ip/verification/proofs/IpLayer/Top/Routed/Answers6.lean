import IpLayer.Lemmas.FrontFitting
import IpLayer.Lemmas.V6.Base.ForUs6Loop
import IpLayer.Top.Rfc.AcquisitionCompletionSteps
import IpLayer.Top.Routed.At
import IpLayer.Top.Routed.ReasonedRun

/-! # What a whole IPv6 packet does to a host

`Answered6` and `Unanswered6`: what the public `arrive` leaves, in the steps of the rules, on a host with any static
routes. The packets have files of their own: `arrive_wrong6` (an error in the headers), `arrive_echo6` (an Echo Request),
`arrive_icmp6` (any other ICMPv6 message) and `arrive_transport6` (no next header, or another upper layer). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerV6 IpLayerAcceptance.Runs IpLayerId4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The call takes the packet in with the one event `ev` of the rules, by the static router `router` if there is one,
from the state `st0` that steps which show nothing lead to. The clock is that of the call; on a host with no IPv6 route
it may stay instead, and then no step has a time and nothing ages. No setting, address, route, Redirect or reassembly changes, and
`ev` leaves the counters of Identifications. -/
structure Answered6 (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (c₀ : Config) (h : Hosted) (now : U64)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (st : IpEvolvedState) (ev : Whole.Ev) (address : TakenAddress)
    (router : Option U128) (st0 : IpEvolvedState)
    (s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (st' : IpEvolvedState) : Prop where
  first : ∃ before, ReasonedRun c₀ st (hostIds s.host) before st0 (hostIds s'.host) ∧ (∀ e ∈ before, Between now.val e) ∧
    ((h.routes6 = [] ∧ s'.host.now = s.host.now ∧ before = [] ∧ st'.q.aged = st.q.aged ∧
        ipNativeRoutedTime c₀ (routedEv ev now address router) = none) ∨ s'.host.now = now)
  step : ReasonedStep c₀ st0 (routedEv ev now address router) st'
  left : RoutedAt mem c₀ h s' st'
  same : st' = { st with q := st'.q } ∧ st'.q.paths.routes = st.q.paths.routes ∧ st'.q.six = st.q.six ∧
    st'.q.reasm = st.q.reasm
  redirect : redirOf s'.host = redirOf s.host

/-- The packet stays unanswered because the ring of owed messages is full, though every message at its head that is too
long for its path has gone: the ring still holds the message whose last fragments fit. It asks for a message (`asks`),
so no other reason fits this case. Only steps that show nothing lead to the state `st'` of the rules. -/
structure Unanswered6 (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (c₀ : Config) (h : Hosted) (now : U64)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (st : IpEvolvedState) (s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (st' : IpEvolvedState) (asks : Prop) : Prop where
  first : ∃ before, ReasonedRun c₀ st (hostIds s.host) before st' (hostIds s'.host) ∧
    (∀ e ∈ before, Between now.val e) ∧ (before = [] ∨ s'.host.now = now)
  left : RoutedAt mem c₀ h s' st'
  same : st' = { st with q := st'.q } ∧ st'.q.paths.routes = st.q.paths.routes ∧ st'.q.six = st.q.six ∧
    st'.q.reasm = st.q.reasm
  redirect : redirOf s'.host = redirOf s.host
  idle : (hostIds s.host).Idle (hostIds s'.host)
  clock : h.routes6 = [] ∧ s'.host.now = s.host.now ∨ s'.host.now = now
  full : st'.q.ring ≤ st'.q.messages
  waits : IpLayerFrontFitting.LeftOwed mem s.host now
  asks : asks

end IpLayerTop
