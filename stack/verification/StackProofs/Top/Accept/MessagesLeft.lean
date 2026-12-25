import IpLayer.Top.Arrive.Redirect4
import IpLayer.Top.Held4
import StackProofs.Lemmas.Driven.IpMemory
import StackProofs.Top.Accept.MessagesEchoCall
import StackProofs.Top.Accept.MessagesRefusalCall
import StackProofs.Top.Accept.MessagesUdp
import StackProofs.Top.Glue.PollNativeUnifiedIpArrivalV4

/-! # What a plain packet leaves of the state of IP

`echo_left`, `upper_left` and `refused_left`: the calls of `MessagesEchoCall`, `MessagesEnter` and
`MessagesRefusalCall`, at every state that the relation of IP reaches. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerTop IpLayerV4
open FictionetSpec.Ip (byteAt v4HeaderLen v4Ihl v4Protocol)
open FictionetSpec.Ip.Host
open IpLayerQueue (Owes)
open Machines (callTime)
open StackDriven.Prepare (ipTakes)
open StackEffect.Tx (ipMem)
open StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

variable {R MB : Usize} {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : List Cidr6} {r4 : List routes.Route4}
  {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128} {six₀ : StartSix} {ctor : Whole.State → Prop}
  {s s' : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState} {most : Nat}
  {p : Slice U8} {owed owed' : List StackBoundary.Frame} {now : U64}

/-- `s'` is `s` after calls at `now` that kept the IPv4 settings and the Redirect in force. -/
structure RoutingKept (s s' : StackDriven.IpState R MB) (now : U64) : Prop where
  clock : s'.host.now.val = max (callTime now) s.host.now.val
  settings : held4 s'.host = held4 s.host

/-- What the calls for the plain packet `p` leave: the answer to it behind the messages that IP owed. -/
structure Left (s s' : StackDriven.IpState R MB) (now : U64) (p : List U8) (owed owed' : List StackBoundary.Frame) :
    Prop where
  kept : RoutingKept s s' now
  owes : Owes (ipMem R MB) s'.host.icmp owed'
  leaves : Leaves s'.host p (Answers4 p) owed owed'

/-- A plain packet is no Redirect. -/
private theorem arrive_still {nets : List (Nat × Nat)} {answer} (plain : PlainPacket nets most p.val)
    (other : octet p.val 9 = 1 → octet p.val 20 = 8)
    (ran : (ipTakes R MB).arrive s now (.Packet (.Ipv4 p .Unicast)) = ok (answer, s')) :
    held4 s'.host = held4 s.host := by
  refine Prod.ext (arrive_given4 StackDriven.ipMem_laws ran)
    ((arrive_redirect4 StackDriven.ipMem_laws ran).resolve_right fun learned => ?_)
  obtain ⟨icmp, type⟩ := BringsRedirect4.isRedirect learned.1
    (whole_ipWire (by rcases plain.2.2.2.2.2.1 with zero | zero <;> rw [zero]))
  rw [show wire p.val = RfcFormIpReading.ipWire p.val from rfl] at icmp type
  rw [v4Protocol, byteAt_ipWire] at icmp
  rw [v4HeaderLen, v4Ihl, byteAt_ipWire, byteAt_ipWire, plain.1, other icmp] at type
  cases type

variable (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
include atSt

private theorem at_base : RoutedV4Base c₀ c e4 r4 r6 { st with q := withShadowQSix st.q s.host.six e6 } :=
  ⟨atSt.cfgBase, atSt.addrs4Eq, atSt.routes4Eq, atSt.routes6Eq⟩

private theorem at_ready : RoutedV4Ready c e4 e6 r4 r6 st.groups4 st.groups6 (withShadowSix s e6)
    (withShadowQSix st.q s.host.six e6) :=
  ⟨atSt.inv.shadowRouted, atSt.v6_entries, atSt.noStale4, atSt.clean6, atSt.aged⟩

private theorem at_owed (owes : Owes (ipMem R MB) s.host.icmp owed) : st.q.owed = owed :=
  Owes.unique (mem := ipMem R MB) atSt.inv.shadowRouted.owed owes

/-- An Echo Request ends in IP. -/
theorem echo_left (owes : Owes (ipMem R MB) s.host.icmp owed) (room : s.host.icmp.len.val < s.host.icmp.count.val)
    (echo : PlainEcho (netsOf e4) most p.val) (now : U64) :
    ∃ s' owed', (ipTakes R MB).arrive s now (.Packet (.Ipv4 p .Unicast)) = ok (.Done, s') ∧
      Left s s' now p.val owed owed' := by
  obtain ⟨host, owed', run, owes', clock, leaves⟩ := echo_call (at_base atSt) (at_ready (st := st) atSt) room echo now
  obtain ⟨s', ran, -, -, same⟩ := (atSt.routedV4View (l₀ := l)).arrive (a := s) ⟨rfl, rfl, rfl⟩ run
  have answers : Answers4 p.val = AnswersEcho p.val := by funext f; exact ite_eq_left echo.2.1
  have still : RoutingKept s s' now :=
    ⟨(congrArg (·.host.now.val) same).trans clock, arrive_still echo.1 (fun _ => echo.2.2.2.1) ran⟩
  have icmp : s'.host.icmp = host.icmp := congrArg (·.host.icmp) same
  have view : ipAdmissionView s'.host = ipAdmissionView host := congrArg (ipAdmissionView ·.host) same
  have at_ : s'.host.now = host.now := congrArg (·.host.now) same
  exact ⟨s', owed', ran, still, by rw [icmp]; exact owes', by
    rw [answers, ← at_owed atSt owes]; unfold Leaves hopBack at *; rw [view, at_]; exact leaves⟩

/-- Every other plain packet goes up, and leaves what IP owes as it was. -/
theorem upper_left (plain : PlainPacket (netsOf e4) most p.val) (other : octet p.val 9 ≠ 1) (now : U64) :
    ∃ proto dg s', (ipTakes R MB).arrive s now (.Packet (.Ipv4 p .Unicast)) = ok (.Up (.Upward (.Transport proto dg)), s') ∧
      proto.val = octet p.val 9 ∧ HandsUp4 c e4 e6 st.groups4 st.groups6 p .Unicast dg ∧
      ∃ q, Entered c e4 e6 r4 r6 { st with q := withShadowQSix st.q s.host.six e6 } (withShadowSix s e6) now
          (withShadowSix s' e6).host q ∧
        ReadsShadowSix s e6 s' (withShadowSix s' e6) ∧
        withShadowSix s' e6 = { withShadowSix s e6 with host := (withShadowSix s' e6).host } := by
  obtain ⟨proto, dg, host, q, run, carries, up, entered⟩ := upper_call (at_base atSt) (at_ready (st := st) atSt) plain other now
  obtain ⟨s', ran, six, limits, same⟩ := (atSt.routedV4View (l₀ := l)).arrive (a := s) ⟨rfl, rfl, rfl⟩ run
  exact ⟨proto, dg, s', ran, carries, up, q, by rw [same]; exact entered, ⟨six, limits, rfl⟩, by rw [same]⟩

/-- A plain packet that goes up and that no transport takes is answered with an error. -/
theorem refused_left (owes : Owes (ipMem R MB) s.host.icmp owed) (room : s.host.icmp.len.val < s.host.icmp.count.val)
    {n : Nat} (within : ErrorsWithin s.host.limit4 n) (few : n ≤ 9) (plain : PlainPacket (netsOf e4) most p.val)
    (other : octet p.val 9 ≠ 1) (now : U64) :
    ∃ proto dg up, (ipTakes R MB).arrive s now (.Packet (.Ipv4 p .Unicast)) = ok (.Up (.Upward (.Transport proto dg)), up) ∧
      proto.val = octet p.val 9 ∧ HandsUp4 c e4 e6 st.groups4 st.groups6 p .Unicast dg ∧
      ∀ why, refusal_of why = ok (some (dg, if octet p.val 9 = 17 then .Port else .Protocol)) →
        ∃ s' owed', (ipTakes R MB).refused up now why = ok s' ∧ Left s s' now p.val owed owed' := by
  obtain ⟨proto, dg, up, ran, carries, hands, q, entered, reads, moved⟩ := upper_left atSt plain other now
  refine ⟨proto, dg, up, ran, carries, hands, fun why reason => ?_⟩
  have packet := (hands_plain plain hands).1
  obtain ⟨host, owed', run, owes', clock, leaves⟩ := refusal_call entered.ready (by rw [entered.icmp]; exact room)
    (by rw [entered.limit4]; exact ErrorsCounted.kept atSt.errors (atSt.now_eq ▸ entered.later))
    (by rw [entered.limit4]; exact within) few hands.cast (by rw [packet]; exact plain) (by rw [packet]; exact other) now reason
  rw [← moved] at run
  obtain ⟨s', refused, -, -, same⟩ := (atSt.routedV4View (l₀ := l)).refused reads run
  have answers : Unreachable4 (unreachableCode (if octet p.val 9 = 17 then .Port else .Protocol)) p.val = Answers4 p.val := by
    funext f
    unfold Answers4
    rw [ite_eq_right other]
    by_cases udp : octet p.val 9 = 17 <;> simp [udp, unreachableCode]
  have icmp : s'.host.icmp = host.icmp := congrArg (·.host.icmp) same
  have view : ipAdmissionView s'.host = ipAdmissionView host := congrArg (ipAdmissionView ·.host) same
  have at_ : s'.host.now = host.now := congrArg (·.host.now) same
  rw [packet, answers, show q.owed = owed from entered.owed.trans (at_owed (st := st) atSt owes)] at leaves
  exact ⟨s', owed', refused, ⟨(congrArg (·.host.now.val) same).trans (clock.trans entered.clock),
    (refused_held4 refused).trans (arrive_still plain (fun icmp => absurd icmp other) ran)⟩, by rw [icmp]; exact owes', by
    unfold Leaves hopBack at *; rw [view, at_]; exact leaves⟩

end StackAccept
