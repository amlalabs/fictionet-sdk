import StackProofs.Top.Glue.PollUdpColdWildcardManyIngressLowerIp
import StackProofs.Top.Glue.PollUdpColdWildcardManyIngressLowerRefusal
import StackProofs.Top.Glue.PollEntryPrefixLowerReadiness

/-! # Link and IP after one native socket-set frame -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_datagrams fictionet_interface_packets
open Machines Machines.Calls
open FictionetSpec.Ip.Host IpLayerTop
open StackDriven.Prepare (linkTakes ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

section AnyUpper

variable {R MB : Usize} {S : Type} {upper : Upper S}

/-- The admitted clock bound survives one delivery, also at `now = U64.MAX`,
where IP's calls run at the last time before it. -/
theorem deliver_ip_packet_call_clock {ip out : StackDriven.IpState R MB} {before after : S} {now : U64}
    {packet : ToIp (Slice U8)} {refused : Option Taken}
    (clock : ip.host.now.val ≤ callTime now) (below : out.host.now.val < U64.max)
    (run : deliver_ip_packet upper ip before now packet = ok (refused, out, after)) :
    out.host.now.val ≤ callTime now := by
  have bound := deliver_ip_packet_clock_le upper run (bound := now)
    (clock.trans (Nat.min_le_left _ _)) (le_refl _)
  exact Nat.le_min.mpr ⟨bound, Nat.le_sub_one_of_lt below⟩

/-- `sync_link_due` writes only the cached Link deadline. -/
private theorem settled_fields {reached final : Stack R MB}
    (run : Stack.sync_link_due reached = ok final) :
    final.link = reached.link ∧ final.ip = reached.ip ∧ final.last_now = reached.last_now := by
  rw [StackEffect.sync_link_due_eq] at run
  split at run <;> (cases Library.ok_inj run; exact ⟨rfl, rfl, rfl⟩)

/-- One native frame for any upper layer whose refusal holds the record it was
handed: Link's and IP's relations on the stack it returned. -/
theorem ingressLowerReturn_of_run
    (holds : ∀ {before after : S} {now : U64} {record why},
      upper.arrive before now record = ok (some why, after) → RfcFormIpReading.ipBackUp why record)
    {before after : S} {start final : Stack R MB} {frame : Slice U8}
    {E : Type} {linkBase : StackDriven.LinkState} {mtu : U32}
    (pack : LinkBundlePack linkBase mtu E)
    (hands : HandsOff (fun link h => ∃ l, pack.Rel₁ link l h)
      (evidenceOk (some (linkSixNoticeMtuOk mtu))))
    {linkLog : List E} {linkHistory : List PollLinkEv}
    (link : pack.Rel₁ start.link linkLog linkHistory)
    {ipCfg : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
    {g4 : List U32} {g6 : List U128} {six : Whole.Six} {ctor : Whole.State → Prop}
    {ipLog : List IpNativeRoutedEv} {ipHistory : List IpEv}
    (ip : IpNativeUnifiedRel ipCfg e4 g4 g6 six ctor start.ip ipLog ipHistory)
    (ipMtu : ipCfg.mtu.val = mtu.val)
    (clock : start.ip.host.now.val ≤ callTime start.last_now)
    (run : Stack.deliver_frame upper start before frame = ok (final, after)) :
    ∃ linkEvents linkCrossed ipEvents ipCrossed,
      IngressLowerReturn upper pack ipCfg e4 g4 g6 six ctor start final before frame
        linkLog linkHistory ipLog ipHistory linkEvents linkCrossed ipEvents ipCrossed := by
  have finish : ∀ {linkOut : StackDriven.LinkState} {ipOut : StackDriven.IpState R MB} {linkCrossed ipCrossed},
      Stack.sync_link_due { start with link := linkOut, ip := ipOut } = ok final →
      LinkFrameCrossed upper start before frame linkCrossed ipCrossed →
      Within pack.Rel₁ pack.r₁ linkLog start.last_now linkOut (linkHistory ++ linkCrossed) →
      Within (IpNativeUnifiedRel ipCfg e4 g4 g6 six ctor) (ipNativeRoutedRfc ipCfg e4 g4 g6 six)
        ipLog start.last_now ipOut (ipHistory ++ ipCrossed) →
      ipOut.host.now.val ≤ callTime start.last_now →
      ∃ linkEvents linkCrossed ipEvents ipCrossed,
        IngressLowerReturn upper pack ipCfg e4 g4 g6 six ctor start final before frame
          linkLog linkHistory ipLog ipHistory linkEvents linkCrossed ipEvents ipCrossed := by
    rintro linkOut ipOut linkCrossed ipCrossed settled crossed
      ⟨_, linkRel, linkEvents, rfl, linkAt, linkOnTime⟩ ⟨_, ipRel, ipEvents, rfl, ipAt, ipOnTime⟩ bound
    obtain ⟨linkEq, ipEq, lastNow⟩ := settled_fields settled
    dsimp only at linkEq ipEq lastNow
    rw [ip.clock clock] at ipAt ipOnTime
    subst linkEq ipEq
    exact ⟨linkEvents, linkCrossed, ipEvents, ipCrossed,
      { crossed, link := linkRel, ip := ipRel, linkAt, linkOnTime, ipAt, ipOnTime, lastNow
        clock := by rw [lastNow]; exact bound
        settled }⟩
  have ipSame : Within (IpNativeUnifiedRel ipCfg e4 g4 g6 six ctor) (ipNativeRoutedRfc ipCfg e4 g4 g6 six)
      ipLog start.last_now start.ip (ipHistory ++ []) := by
    simpa using Within.start ip
  unfold Stack.deliver_frame at run
  obtain ⟨⟨_, _⟩, native, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _⟩, branch, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, settled, run⟩ := Library.bind_ok_inv run
  obtain rfl := (Library.ok_pair_inj run).1
  obtain ⟨arrival, _, arrived, _, handled⟩ := pack.m₁.arrive start.last_now { bytes := frame } link
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (arrived.symm.trans native))
  cases arrival with
  | Held => exact (LinkEffect.arrive_ne_held _ _ _ _ _ native).elim
  | Done =>
    unfold Stack.link_took at branch
    obtain ⟨ipOut, unblocked, branch⟩ := Library.bind_ok_inv branch
    obtain ⟨_, _, branch⟩ := Library.bind_ok_inv branch
    obtain rfl := (Library.ok_pair_inj branch).1
    obtain ⟨reached, same, _, next⟩ := ipNativeUnifiedRel_unblocked_spec ip
    obtain rfl : reached = ipOut := Library.ok_inj (same.symm.trans unblocked)
    have bound := (ip_unblocked_keeps_now unblocked).symm ▸ clock
    have ipNext : Within (IpNativeUnifiedRel ipCfg e4 g4 g6 six ctor) (ipNativeRoutedRfc ipCfg e4 g4 g6 six)
        ipLog start.last_now reached (ipHistory ++ []) := by
      simpa using Within.start next
    rcases handled with ⟨es, related, at', onTime, _⟩ | ⟨_, _, _, es, related, at', onTime⟩
    · exact finish settled (.taken arrived)
        (Within.grow (Stamped.refl _ _) (related (by simp)) at' onTime) ipNext bound
    · exact finish settled (.untaken arrived)
        (Within.grow (Stamped.refl _ _) related at' onTime) ipNext bound
  | Refused why =>
    obtain rfl := (Library.ok_pair_inj branch).1
    rcases handled with ⟨es, related, at', onTime, _⟩ | ⟨bad, _⟩
    · exact finish settled (.refused arrived)
        (Within.grow (Stamped.refl _ _) (related (by simp)) at' onTime) ipSame clock
    · cases bad
  | Up packet =>
    rcases handled with ⟨es, related, at', onTime, _, refuse⟩ | ⟨bad, _⟩
    · obtain ⟨⟨refused, _, _⟩, delivered, branch⟩ := Library.bind_ok_inv branch
      have admitted : linkSixNoticeMtuOk mtu packet :=
        hands _ _ packet ⟨_, related (by simp)⟩ (by simp [Machines.Calls.answer])
      obtain ⟨ipCrossed, crossed, ipNext⟩ := ipPacketCrossed_of_run holds
        (ipNativeUnifiedRel_arrive ipMtu start.last_now packet ip clock admitted) delivered
      have bound := deliver_ip_packet_call_clock clock
        (by obtain ⟨_, rel, _⟩ := ipNext; exact rel.now_below_max) delivered
      cases refused with
      | none =>
        obtain rfl := (Library.ok_pair_inj branch).1
        exact finish settled (.up arrived crossed)
          (Within.grow (Stamped.refl _ _) (related (by simp)) at' onTime) ipNext bound
      | some why =>
        unfold Stack.ip_refused at branch
        obtain ⟨_, linkRefused, branch⟩ := Library.bind_ok_inv branch
        obtain ⟨_, _, branch⟩ := Library.bind_ok_inv branch
        obtain rfl := (Library.ok_pair_inj branch).1
        obtain ⟨_, _, refusedRun, next, refusedAt, refusedOnTime⟩ := refuse packet rfl why trivial
        obtain rfl := Library.ok_inj (refusedRun.symm.trans linkRefused)
        exact finish settled (.up arrived crossed)
          (Within.grow ((Stamped.refl _ _).grow at' onTime)
            (by simpa [Machines.Calls.answer] using next) refusedAt refusedOnTime) ipNext bound
    · cases bad

end AnyUpper

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
variable (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- One native frame into the socket set, from the Link, IP and clock premises
of `coldWildcardMany_deliver_configured_frame`: the same premises hold on the
stack it returned, for the next frame. -/
theorem coldWildcardMany_ingress_lower_of_run
    {before after : Socks} {start final : Stack R MB} {frame : Slice U8}
    {E : Type} {linkBase : StackDriven.LinkState} {mtu : U32}
    (pack : LinkBundlePack linkBase mtu E)
    (hands : HandsOff (fun link h => ∃ l, pack.Rel₁ link l h)
      (evidenceOk (some (linkSixNoticeMtuOk mtu))))
    {linkLog : List E} {linkHistory : List PollLinkEv}
    (link : pack.Rel₁ start.link linkLog linkHistory)
    {ipCfg : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
    {g4 : List U32} {g6 : List U128} {six : Whole.Six} {ctor : Whole.State → Prop}
    {ipLog : List IpNativeRoutedEv} {ipHistory : List IpEv}
    (ip : IpNativeUnifiedRel ipCfg e4 g4 g6 six ctor start.ip ipLog ipHistory)
    (ipMtu : ipCfg.mtu.val = mtu.val)
    (clock : start.ip.host.now.val ≤ callTime start.last_now)
    (run : Stack.deliver_frame (socketUpper tcp udp) start before frame = ok (final, after)) :
    ∃ linkEvents linkCrossed ipEvents ipCrossed,
      IngressLowerReturn (socketUpper tcp udp) pack ipCfg e4 g4 g6 six ctor start final before frame
        linkLog linkHistory ipLog ipHistory linkEvents linkCrossed ipEvents ipCrossed :=
  ingressLowerReturn_of_run (socket_arrive_refusal_holds tcp udp) pack hands link ip ipMtu clock run

#print axioms ingressLowerReturn_of_run
#print axioms coldWildcardMany_ingress_lower_of_run

end StackGlue.Poll
