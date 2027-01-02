import IpLayer.Top.Arrive.Redirect4
import IpLayer.Top.Held4
import StackProofs.Lemmas.Driven.IpMemory
import StackProofs.Top.Accept.MessagesEchoCall
import StackProofs.Top.Accept.MessagesRefusalCall
import StackProofs.Top.Accept.MessagesUdp
import StackProofs.Top.Glue.PollNativeUnifiedIpRel

/-! # What a plain packet leaves of the state of IP

`echo_left`, `upper_left` and `refused_left`: the calls of `MessagesEchoCall`, `MessagesEnter` and
`MessagesRefusalCall`, at every state that the relation of IP reaches. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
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

variable {im : IpMemory} {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4}
  {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128} {six₀ : StartSix} {ctor : Whole.State → Prop}
  {s s' : StackDriven.IpState im} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState} {most : Nat}
  {p : Slice U8} {owed owed' : List StackBoundary.Frame} {now : U64}

/-- `s'` is `s` after calls at `now` that kept the IPv4 settings and the Redirect in force. -/
structure RoutingKept (s s' : StackDriven.IpState im) (now : U64) : Prop where
  clock : s'.host.now.val = max (callTime now) s.host.now.val
  settings : held4 s'.host = held4 s.host

/-- What the calls for the plain packet `p` leave: the answer to it behind the messages that IP owed. -/
structure Left (s s' : StackDriven.IpState im) (now : U64) (p : List U8) (owed owed' : List StackBoundary.Frame) :
    Prop where
  kept : RoutingKept s s' now
  owes : Owes (ipMem im) s'.host.icmp owed'
  reports : s'.host.reports = s.host.reports
  leaves : Leaves s'.host p (Answers4 p) owed owed'

/-- A plain packet is no Redirect. -/
private theorem arrive_still {nets : List (Nat × Nat)} {answer} (plain : PlainPacket nets most p.val)
    (other : octet p.val 9 = 1 → octet p.val 20 = 8)
    (ran : (ipTakes im).arrive s now (.Packet (.Ipv4 p .Unicast)) = ok (answer, s')) :
    held4 s'.host = held4 s.host := by
  refine Prod.ext (arrive_given4 StackDriven.ipMem_laws ran)
    ((arrive_redirect4 StackDriven.ipMem_laws ran).resolve_right fun learned => ?_)
  obtain ⟨icmp, type⟩ := BringsRedirect4.isRedirect learned
    (whole_ipWire plain.taken.whole)
  rw [show wire p.val = RfcFormIpReading.ipWire p.val from rfl] at icmp type
  rw [v4Protocol, byteAt_ipWire] at icmp
  rw [v4HeaderLen, v4Ihl, byteAt_ipWire, byteAt_ipWire, plain.1, other icmp] at type
  cases type

variable (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
include atSt

private theorem at_base : RoutedV4Base c₀ c e4 r4 r6 st :=
  ⟨atSt.cfgBase, atSt.addrs4Eq, atSt.routes4Eq, atSt.routes6Eq, atSt.dueFits⟩

private theorem at_ready : RoutedV4Ready c e4 e6 r4 r6 st.groups4 st.groups6 s st.q :=
  ⟨atSt.inv, atSt.v6_entries, atSt.noStale4, atSt.clean6, atSt.aged⟩

private theorem at_owed (owes : Owes (ipMem im) s.host.icmp owed) : st.q.owed = owed :=
  atSt.inv.owed.unique owes

/-- An Echo Request ends in IP. -/
theorem echo_left (owes : Owes (ipMem im) s.host.icmp owed) (room : s.host.icmp.len.val < s.host.icmp.most.val) (spare : Spare owed)
    (echo : PlainEcho (netsOf e4) most p.val) (now : U64) :
    ∃ s' owed', (ipTakes im).arrive s now (.Packet (.Ipv4 p .Unicast)) = ok (.Done, s') ∧
      Left s s' now p.val owed owed' := by
  obtain ⟨host, owed', run, owes', clock, leaves⟩ := echo_call (at_base atSt) (at_ready atSt) room ((at_owed atSt owes).symm ▸ spare) echo now
  have answers : Answers4 p.val = AnswersEcho p.val := by funext f; exact ite_eq_left echo.2.1
  exact ⟨_, owed', run, ⟨clock, arrive_still echo.1 (fun _ => echo.2.2.2.1) run⟩, owes',
    IpLayerTop.reports_of_groupsRead (arrive_held run).groups, by
    rw [answers, ← at_owed atSt owes]; exact leaves⟩

/-- Every other packet that IP takes goes up, and leaves what IP owes as it was. -/
theorem upper_left (plain : TakenPacket (netsOf e4) p.val) (other : octet p.val 9 ≠ 1) (now : U64) :
    ∃ proto dg s', (ipTakes im).arrive s now (.Packet (.Ipv4 p .Unicast)) = ok (.Up (.Upward (.Transport proto dg)), s') ∧
      proto.val = octet p.val 9 ∧ HandsUp4 c e4 e6 st.groups4 st.groups6 p .Unicast dg ∧
      ∃ q, Entered c e4 e6 r4 r6 st s now s'.host q ∧ s' = { s with host := s'.host } := by
  obtain ⟨proto, dg, host, q, run, carries, up, entered⟩ := upper_call (at_base atSt) (at_ready atSt) plain other now
  exact ⟨proto, dg, _, run, carries, up, q, entered, rfl⟩

/-- A plain packet that goes up and that no transport takes is answered with an error. -/
theorem refused_left (owes : Owes (ipMem im) s.host.icmp owed) (room : s.host.icmp.len.val < s.host.icmp.most.val) (spare : Spare owed)
    {n : Nat} (within : ErrorsWithin s.host.limit4 n) (few : n ≤ 9) (plain : PlainPacket (netsOf e4) most p.val)
    (other : octet p.val 9 ≠ 1) (now : U64) :
    ∃ proto dg up, (ipTakes im).arrive s now (.Packet (.Ipv4 p .Unicast)) = ok (.Up (.Upward (.Transport proto dg)), up) ∧
      proto.val = octet p.val 9 ∧ HandsUp4 c e4 e6 st.groups4 st.groups6 p .Unicast dg ∧
      ∀ why, refusal_of why = ok (some (dg, if octet p.val 9 = 17 then .Port else .Protocol)) →
        ∃ s' owed', (ipTakes im).refused up now why = ok s' ∧ Left s s' now p.val owed owed' := by
  obtain ⟨proto, dg, up, ran, carries, hands, q, entered, moved⟩ := upper_left atSt plain.taken other now
  refine ⟨proto, dg, up, ran, carries, hands, fun why reason => ?_⟩
  have packet := (hands_plain plain.taken hands).1.trans plain.uncut
  have before : q.owed = owed := entered.owed.trans (at_owed atSt owes)
  obtain ⟨host, owed', run, owes', clock, leaves⟩ := refusal_call entered.ready (by rw [entered.icmp]; exact room) (before.symm ▸ spare)
    (by rw [entered.limit4]; exact ErrorsCounted.kept atSt.errors (atSt.now_eq ▸ entered.later))
    (by rw [entered.limit4]; exact within) few hands.cast (by rw [packet]; exact plain) (by rw [packet]; exact other) now reason
  rw [← moved] at run
  have answers : Unreachable4 (unreachableCode (if octet p.val 9 = 17 then .Port else .Protocol)) p.val = Answers4 p.val := by
    funext f
    unfold Answers4
    rw [ite_eq_right other]
    by_cases udp : octet p.val 9 = 17 <;> simp [udp, unreachableCode]
  rw [packet, answers, before] at leaves
  exact ⟨_, owed', run, ⟨clock.trans entered.clock,
    (refused_held4 run).trans (arrive_still plain (fun icmp => absurd icmp other) ran)⟩, owes',
    IpLayerTop.reports_of_groupsRead ((arrive_held ran).trans (refused_held run)).groups, leaves⟩

end StackAccept
