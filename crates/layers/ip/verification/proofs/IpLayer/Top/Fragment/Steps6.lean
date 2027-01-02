import IpLayer.Top.Rfc.AcquisitionCompletionSteps
import IpLayer.Top.Routed.At
import IpLayer.Top.Routed.ReasonedRun

/-! # The steps of the rules for an IPv6 fragment that arrives

`Fragment6`: it is dropped, or it is kept and waits, its datagram ends, or IP holds the packet put together
(`Last6`, `Holds6`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerV6 IpLayerAcceptance.Runs IpLayerId4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The event ends an IPv6 reassembly that is finished, with or without the message that it asks for, or that the rules drop, at
`now` if it has a time. -/
def Ends6 (now : Nat) : Whole.Ev → Prop
  | .completeReasm6 .. | .dropReasm6 .. | .refused (.completed _) _ => True
  | .completeReasmIcmp6 at_ .. | .completeReasmReject6 at_ .. => at_ = now
  | _ => False

/-- IP holds the packet put together: `held` gives it up, as the event that ends its reassembly says, and `release`
lets it go. Refusing it is refusing a packet that came whole. `address` is what the host takes in for it. No unfinished
reassembly has its key. -/
structure Holds6 (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (c₀ : Config) (h : Hosted)
    (now : U64) (address : TakenAddress) (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (st : IpEvolvedState) : Prop where
  gives : ∃ k full group ev above up free,
    st.q.held = some k ∧ Completed6 st.q k full group ∧ address = st.takenFor6 c₀ now full ∧
    (∀ e ∈ st.q.reasm, e.1 = k → ∃ n z, Finished e.2 n z) ∧
    ((∃ out, ev = .completeReasm6 k full group out) ∨ ∃ out act, ev = .completeReasmIcmp6 now.val k full group out act []) ∧
    ReasonedStep c₀ st (routedEv ev now address none) { st with q := released st.q k } ∧
    ipNativeRoutedUp c₀ (routedEv ev now address none) = [up] ∧
    (ipCompletionNativeLayer mem).held s = ok (some above) ∧ ReadUp6 above up ∧
    (∀ protocol d, above = .Upward (.Transport protocol d) →
      wire d.packet.val = full ∧ (IpLayerV4.castOf d.link != .unicast) = group) ∧
    RoutedAt mem c₀ h free { st with q := released st.q k } ∧ free.host = s.host ∧
    ∀ at_, (ipCompletionNativeLayer mem).HoldsInst.release s at_ none = ok free ∧
      ∀ why, RfcFormIpReading.ipBackUp why above → ∃ kept,
        (ipCompletionNativeLayer mem).held_refused s why = ok kept ∧
        (ipCompletionNativeLayer mem).HoldsInst.release s at_ (some kept) =
          (ipCompletionNativeLayer mem).refused free at_ why

/-- How the packet put together last ends, from the state `st` of the rules and the counters `i`, with the steps `es`:
the fragment waits, its datagram ends with nothing for a transport, or IP holds the packet for one. -/
abbrev Last6 (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (c₀ : Config) (h : Hosted) (now : U64)
    (address : TakenAddress) (st : IpEvolvedState) (i : Whole.Ids4)
    (a : fictionet_core.layer.Arrival RfcFormIpReading.IpLayerUp fictionet_interface_packets.Taken)
    (s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (es : List IpNativeRoutedEv) (st' : IpEvolvedState) : Prop :=
  (a = .Done ∧ es = [] ∧ st' = st ∧ RoutedAt mem c₀ h s' st' ∧ i.Idle (hostIds s'.host)) ∨
    (a = .Done ∧ RoutedAt mem c₀ h s' st' ∧ ∃ room st0 ev router,
      es = room ++ [routedEv ev now address router] ∧ ReasonedRun c₀ st i room st0 (hostIds s'.host) ∧
      (∀ e ∈ room, Between now.val e) ∧ Ends6 now.val ev ∧ ipNativeRoutedUp c₀ (routedEv ev now address router) = [] ∧
      ReasonedStep c₀ st0 (routedEv ev now address router) st') ∨
    (a = .Held ∧ es = [] ∧ st' = st ∧ Holds6 mem c₀ h now address s' st' ∧ i.Idle (hostIds s'.host))

/-- What the steps `es` make of a fragment that `st` holds: each datagram it finishes that is a fragment itself is kept
as one, after the reassemblies that are due, and the last one ends as `Last6` says. -/
def Turned6 (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (c₀ : Config) (h : Hosted) (now : U64)
    (address : TakenAddress) (st : IpEvolvedState) (i : Whole.Ids4)
    (a : fictionet_core.layer.Arrival RfcFormIpReading.IpLayerUp fictionet_interface_packets.Taken)
    (s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (es : List IpNativeRoutedEv) (st' : IpEvolvedState) : Prop :=
  ∃ turns after st2 i2, es = turns ++ after ∧ ReasonedRun c₀ st i turns st2 i2 ∧
    (∀ e ∈ turns, Between now.val e ∨ ∃ k full g position field,
      e = routedEv (.completeReasmFrag6 now.val k full g position field) now address none) ∧
    Last6 mem c₀ h now address st2 i2 a s' after st'

/-- What becomes at `now` of the packet `p`, a fragment, with the answer `a`, the state `s'` and the steps `es` of the
rules from `st` to `st'`, which take the counters from `i` to those of `s'`. First reassemblies end at their deadline.
Then it is dropped, or it is kept. When it finishes its reassembly and the packet put together is a fragment itself,
that one is kept too, and so on. In the end the fragment waits, the last packet ends with nothing for a transport, or
IP holds it for one. -/
inductive Fragment6 (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (c₀ : Config) (h : Hosted)
    (now : U64) (p : List UInt8) (group : Bool) (st : IpEvolvedState) (i : Whole.Ids4) :
    fictionet_core.layer.Arrival RfcFormIpReading.IpLayerUp fictionet_interface_packets.Taken →
      Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → List IpNativeRoutedEv → IpEvolvedState → Prop where
  | dropped {s'} {before : List IpNativeRoutedEv} {st0 : IpEvolvedState} {ev : Whole.Ev}
      (first : ReasonedRun c₀ st i before st0 (hostIds s'.host)) (quiet : ∀ e ∈ before, Between now.val e)
      (kind : ev = .recv6 p group .none)
      (drop : ReasonedStep c₀ st0 (routedEv ev now (st.takenFor6 c₀ now p) none) st0)
      (left : RoutedAt mem c₀ h s' st0) :
      Fragment6 mem c₀ h now p group st i .Done s' (before ++ [routedEv ev now (st.takenFor6 c₀ now p) none]) st0
  | kept {a s'} {before es : List IpNativeRoutedEv} {st0 st1 st' : IpEvolvedState} {position field : Nat}
      {i0 : Whole.Ids4} (first : ReasonedRun c₀ st i before st0 i0) (quiet : ∀ e ∈ before, Between now.val e)
      (keep : ReasonedStep c₀ st0
        (routedEv (.frag6 now.val p group position field) now (st.takenFor6 c₀ now p) none) st1)
      (rest : Turned6 mem c₀ h now (st.takenFor6 c₀ now p) st1 i0 a s' es st') :
      Fragment6 mem c₀ h now p group st i a s'
        (before ++ routedEv (.frag6 now.val p group position field) now (st.takenFor6 c₀ now p) none :: es) st'

/-- What the arrival of a fragment leaves as it was: only the state of the rules between two calls changes, and in it
neither the routes nor the addresses of the link. The Redirect stays, and the clock is `now`, or as before when no step
has a time. -/
abbrev Stays6 (c₀ : Config) (now : U64) (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (st : IpEvolvedState)
    (s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (es : List IpNativeRoutedEv) (st' : IpEvolvedState) : Prop :=
  st' = { st with q := st'.q } ∧ st'.q.paths.routes = st.q.paths.routes ∧ st'.q.six = st.q.six ∧
    redirOf s'.host = redirOf s.host ∧
    ((s'.host.now = s.host.now ∧ ∀ e ∈ es, ipNativeRoutedTime c₀ e = none) ∨ s'.host.now = now)

open scoped Classical in
/-- `v6.gather` does with the fragment `p` what the steps of `Fragment6` say. -/
abbrev Gathers6 (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (c₀ : Config) (h : Hosted) (now : U64)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (st : IpEvolvedState) (cast : fictionet_interface_packets.LinkCast)
    (p : Slice U8) (header : fictionet_proto_ip.ipv6.Packet) (at_f : Usize) : Prop :=
  ∃ a s' es st', v6.gather mem s now cast p header at_f = ok (a, s') ∧
    Fragment6 mem c₀ h now (wire p.val) (cast != .Unicast) st (hostIds s.host) a s' es st' ∧ Stays6 c₀ now s st s' es st'

end IpLayerTop
