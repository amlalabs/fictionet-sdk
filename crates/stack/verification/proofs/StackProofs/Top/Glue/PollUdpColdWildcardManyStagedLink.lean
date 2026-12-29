import StackProofs.Top.Glue.PollConfiguredNativeAdmissionCore
import StackProofs.Top.Glue.PollUdpColdWildcardPublicPrefixSources
import StackProofs.Top.Glue.PollUdpColdWildcardManyIngressLower
import StackProofs.Top.Glue.PollUdpColdWildcardManyIngressLowerRefusal
import StackProofs.Top.Glue.PollUdpColdWildcardArrivalShadow
import StackProofs.Top.Glue.PollUdpColdWildcardArrivalNative
import StackProofs.Top.Glue.PollUdpColdWildcardPullQuietHead
import StackProofs.Top.Glue.PollUdpColdWildcardPullQuietTracked
import StackProofs.Top.Glue.PollReceiveUpperEffects
import StackProofs.Top.Glue.PollEntryLinkClockSpec

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open IpLayerTop FictionetSpec.Ip.Host Machines Machines.Calls UdpLayerTop

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {E : Type} {linkBase : lm.State} {mtu : U32}
variable {cfg : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
variable {g4 : List U32} {g6 : List U128} {six : StartSix} {ctor : Whole.State → Prop}
variable {pack : LinkBundlePack linkBase mtu E}

/-- The real Link state may be behind its proved time target. This witness
records that state and its existing staged relation, with the same reached
native IP and its actual clock admission. -/
structure ColdWildcardStagedLower (pack : LinkBundlePack linkBase mtu E)
    (laws : LinkStagedClockLaws lm im pack.Rel₁)
    (cfg : fictionet_layer_ip.Config) (e4 : List fictionet_layer_ip.Cidr4)
    (g4 : List U32) (g6 : List U128) (six : StartSix) (ctor : Whole.State → Prop)
    (stack : stackOn! lm im) (target : U64) (ll : List E) (lh : List PollLinkEv)
    (il : List IpNativeRoutedEv) (ih : List IpEv) : Prop where
  link : laws.Stage stack.link target ll lh
  targetTime : target.val ≤ (Machines.callNow stack.last_now).val
  ip : IpNativeUnifiedRel cfg e4 g4 g6 six ctor stack.ip il ih
  clock : stack.ip.host.now.val ≤ callTime stack.last_now

/-- A native delivery overwrites Link with the result of its actual arrival
before any subsequent callback. The staged arrival bridge thus preserves
the entire native delivery, including UDP and the cached deadline. -/
theorem deliver_frame_eq_of_link_arrive_eq {S : Type} {upper : Upper S}
    {stack : stackOn! lm im} {link : lm.State} {sockets : S} {frame : Slice U8}
    (actual : lm.takes.arrive stack.link stack.last_now {bytes := frame} =
      lm.takes.arrive link stack.last_now {bytes := frame}) :
    Stack.deliver_frame lm.mem im.mem upper stack sockets frame =
      Stack.deliver_frame lm.mem im.mem upper {stack with link} sockets frame := by
  unfold Stack.deliver_frame
  change (_ : Result (stackOn! lm im × S)) =
    (do
      let (a, reached) ← lm.takes.arrive link stack.last_now {bytes := frame}
      let (s, out) ← match a with
        | .Done => Stack.link_took lm.mem im.mem upper {stack with link := reached} sockets
        | .Up packet => do
          let (refused, ip, sockets') ← deliver_ip_packet upper im.mem stack.ip sockets stack.last_now packet
          match refused with
          | none => ok ({stack with link := reached, ip}, sockets')
          | some why => Stack.ip_refused lm.mem im.mem upper {stack with link := reached, ip} sockets' stack.last_now why
        | .Held => do
          let out ← upper.unblocked sockets
          ok ({stack with link := reached}, out)
        | .Refused _ => ok ({stack with link := reached}, sockets)
      let final ← Stack.sync_link_due lm.mem im.mem s
      ok (final, out))
  rw [← actual]
  rfl

#print axioms deliver_frame_eq_of_link_arrive_eq
end StackGlue.Poll
