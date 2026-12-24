import IpLayer.Top.Rfc.AcquisitionCompletionSteps
import IpLayer.Top.Routed.At

/-! # An IPv6 fragment arrives

`arrive_fragment6`: what `arrive` answers and leaves for a packet whose headers the decoder reads to a Fragment
header, in the steps of the rules (`Whole.Step`), with static routes and without. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerV6 IpLayerAcceptance.Runs
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines

set_option autoImplicit false
set_option warningAsError false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The event ends an IPv6 reassembly that is finished or that the rules drop, at `now` if it has a time. -/
def Ends6 (now : Nat) : Whole.Ev → Prop
  | .completeReasm6 .. | .dropReasm6 .. => True
  | .completeReasmIcmp6 at_ .. | .completeReasmReject6 at_ .. => at_ = now
  | _ => False

/-- IP holds the packet put together: `held` gives it up, as the event that ends its reassembly says, and `release`
lets it go. Refusing it is refusing a packet that came whole. -/
structure Holds6 (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (c₀ : Config) (h : Hosted)
    (now : U64) (address : TakenAddress) (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (st : IpEvolvedState) : Prop where
  gives : ∃ k full group ev above up free,
    st.q.held = some k ∧ Completed6 st.q k full group ∧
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

/-- What becomes at `now` of the packet `p`, a fragment, with the answer `a`, the state `s'` and the steps `es` of the
rules from `st` to `st'`. First reassemblies end at their deadline. Then it is dropped, or it is kept. When it finishes
its reassembly and the packet put together is a fragment itself, that one is kept too, and so on. In the end the
fragment waits, the last packet ends with nothing for a transport, or IP holds it for one. -/
inductive Fragment6 (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (c₀ : Config) (h : Hosted)
    (now : U64) (p : List UInt8) (group : Bool) (st : IpEvolvedState) :
    fictionet_core.layer.Arrival RfcFormIpReading.IpLayerUp fictionet_interface_packets.Taken →
      Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → List IpNativeRoutedEv → IpEvolvedState → Prop where
  | dropped {s'} {before : List IpNativeRoutedEv} {st0 : IpEvolvedState} {ev : Whole.Ev}
      (first : ReasonedRun c₀ st before st0) (quiet : ∀ e ∈ before, Between now.val e)
      (kind : ev = .recv6 p group .none ∨ ev = .dropFull6 now.val p group)
      (drop : ReasonedStep c₀ st0 (routedEv ev now (st.takenFor6 c₀ now p) none) st0)
      (left : RoutedAt mem c₀ h s' st0) :
      Fragment6 mem c₀ h now p group st .Done s' (before ++ [routedEv ev now (st.takenFor6 c₀ now p) none]) st0
  | kept {a s'} {before turns after : List IpNativeRoutedEv} {st0 st1 st2 st' : IpEvolvedState} {position field : Nat}
      (first : ReasonedRun c₀ st before st0) (quiet : ∀ e ∈ before, Between now.val e)
      (keep : ReasonedStep c₀ st0
        (routedEv (.frag6 now.val p group position field) now (st.takenFor6 c₀ now p) none) st1)
      (more : ReasonedRun c₀ st1 turns st2)
      (each : ∀ e ∈ turns, Between now.val e ∨ ∃ k full g position field,
        e = routedEv (.completeReasmFrag6 now.val k full g position field) now (st.takenFor6 c₀ now p) none)
      (last :
        (a = .Done ∧ after = [] ∧ st' = st2 ∧ RoutedAt mem c₀ h s' st') ∨
        (a = .Done ∧ RoutedAt mem c₀ h s' st' ∧ ∃ room st3 ev router,
          after = room ++ [routedEv ev now (st.takenFor6 c₀ now p) router] ∧ ReasonedRun c₀ st2 room st3 ∧
          (∀ e ∈ room, Between now.val e) ∧ Ends6 now.val ev ∧
          ipNativeRoutedUp c₀ (routedEv ev now (st.takenFor6 c₀ now p) router) = [] ∧
          ReasonedStep c₀ st3 (routedEv ev now (st.takenFor6 c₀ now p) router) st') ∨
        (a = .Held ∧ after = [] ∧ st' = st2 ∧ Holds6 mem c₀ h now (st.takenFor6 c₀ now p) s' st')) :
      Fragment6 mem c₀ h now p group st a s'
        (before ++ routedEv (.frag6 now.val p group position field) now (st.takenFor6 c₀ now p) none :: (turns ++ after)) st'

/-- **An IPv6 fragment arrives.** The call answers, and what it answers and leaves is `Fragment6`: steps of the rules,
each with its reason. Only what an arrival may change has changed: the routes the rules hold, the IPv6 table and the Redirect
stay, and the clock is that of the call, or as before when no step has a time. -/
theorem arrive_fragment6 {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {c₀ : Config} {h : Hosted}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {st : IpEvolvedState} (at_ : RoutedAt mem c₀ h s st)
    (now : U64) (forward : s.host.now.val ≤ (callNow now).val) (p : Slice U8) (group : Bool)
    {header : fictionet_proto_ip.ipv6.Packet} {offset : Usize}
    (decode : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
      ok (.Ok header))
    (fragment : header.tail = .Fragment offset) :
    ∃ a s' es st', (ipCompletionNativeLayer mem).arrive s now (.Packet (.Ipv6 p group)) = ok (a, s') ∧
      Fragment6 mem c₀ h (callNow now) (wire p.val) group st a s' es st' ∧
      st' = { st with q := st'.q } ∧ st'.q.paths.routes = st.q.paths.routes ∧ st'.q.six = st.q.six ∧
      redirOf s'.host = redirOf s.host ∧
      ((s'.host.now = s.host.now ∧ ∀ e ∈ es, ipNativeRoutedTime c₀ e = none) ∨ s'.host.now = callNow now) := by
  sorry

end IpLayerTop
