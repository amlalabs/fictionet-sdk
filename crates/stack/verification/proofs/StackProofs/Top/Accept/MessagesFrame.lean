import LinkLayer.Top.BareArrive
import StackProofs.Top.Accept.MessagesLeft
import StackProofs.Top.Accept.MessagesUpper
import StackProofs.Top.Accept.TransportsRest
import StackProofs.Top.Glue.PollNetTraceIpReceiveRan
import StackProofs.Top.Glue.PollPublicPollJoinUdpQuiet
import StackProofs.Top.Glue.PollPublicUdpRoomLifetimeUpper

/-! # What one plain frame on bare IP leaves

`frame_left`: the delivery of a plain Echo Request, or of a plain packet that is for no socket, leaves the answer to it
behind the messages that IP owed, and TCP owes no more than before. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerTop
open FictionetSpec.Ip.Host
open IpLayerQueue (Owes)
open StackDriven.Prepare (ipTakes)
open StackEffect.Tx (ipMem)
open StackGlue.Poll

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackAccept

variable {p : PublicProfile} {m : PublicModel p} {s s' : stackOn! p.link p.ip} {set set' : p.Sockets} {frame : Slice U8}
  {told : List PublicUdpHistoryItem} {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4}
  {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128} {six₀ : StartSix} {ctor : Whole.State → Prop}
  {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState} {most : Nat} {owed : List StackBoundary.Frame}

/-- Link hands up the IPv4 packet that came in the frame. -/
def LinkHands {im : IpMemory} (stack : stackOn! lm im) (frame packet : Slice U8) : Prop :=
  ∃ link, lm.takes.arrive stack.link stack.last_now { bytes := frame } =
    ok (.Up (.Packet (.Ipv4 packet .Unicast)), link)

/-- A link on bare IP hands up a plain packet that is no longer than its receive limit. -/
theorem link_hands_plain (bare : s.link.medium = .Ip) (fits : frame.length ≤ s.link.receive_limit.val)
    (first : octet frame.val 0 = 0x45) :
    LinkHands s frame frame := by
  refine ⟨s.link, (LinkLayerTop.bare_arrive_eq _ bare _ _).trans ?_⟩
  cases bytes : frame.val with
  | nil => rw [bytes] at first; cases first
  | cons head _ =>
    rw [bytes] at first
    have nibble : head.val / 16 = 4 := by rw [show head.val = 0x45 from first]
    dsimp only
    simp only [fits, ↓reduceIte, List.head?_cons, nibble]

/-- What holds of the transports before a packet holds after it, when `unblocked` keeps it and so does what IP hands up. -/
private theorem upper_kept {P : p.Sockets → Prop} {packet : Slice U8} {answer} {after} (hands : LinkHands s frame packet)
    (ran : Stack.deliver_frame p.link.mem p.ip.mem (socketUpper p.tcp p.udp) s set frame = ok (s', set'))
    (arrives : (ipTakes p.ip).arrive s.ip s.last_now (.Packet (.Ipv4 packet .Unicast)) = ok (answer, after))
    (unblocked : ∀ {u next}, (socketUpper p.tcp p.udp).unblocked u = ok next → P u → P next) (before : P set)
    (upward : answer = .Done ∨ ∃ handed, answer = .Up handed ∧ is_error handed = ok false ∧
      ∀ {first why next}, StackEffect.RouteTold (socketUpper p.tcp p.udp) s.ip s.last_now set first →
        (socketUpper p.tcp p.udp).arrive first s.last_now handed = ok (why, next) → P first → P next) : P set' := by
  obtain ⟨_, lower⟩ := hands
  unfold Stack.deliver_frame at ran
  obtain ⟨_, again, ran⟩ := Library.bind_ok_inv ran
  cases Library.ok_inj (lower.symm.trans again)
  simp only [uncurry_apply_pair] at ran
  obtain ⟨⟨_, last⟩, ran, out⟩ := Library.bind_ok_inv ran
  simp only [uncurry_apply_pair] at out
  obtain ⟨_, -, out⟩ := Library.bind_ok_inv out
  cases Library.ok_inj out
  obtain ⟨⟨why, _, next⟩, delivered, ran⟩ := Library.bind_ok_inv ran
  unfold deliver_ip_packet at delivered
  obtain ⟨first, told, delivered⟩ := StackEffect.RouteTold.of_run delivered
  have kept := told.keeps before (unblocked · before)
  obtain ⟨_, again, delivered⟩ := Library.bind_ok_inv delivered
  cases Library.ok_inj (arrives.symm.trans again)
  obtain ⟨rfl, there⟩ : why = none ∧ P next := by
    rcases upward with rfl | ⟨_, rfl, no, keeps⟩
    · obtain ⟨_, heard, delivered⟩ := Library.bind_ok_inv delivered
      cases Library.ok_inj delivered
      exact ⟨rfl, unblocked heard kept⟩
    · obtain ⟨_, flag, delivered⟩ := Library.bind_ok_inv delivered
      cases Library.ok_inj (no.symm.trans flag)
      obtain ⟨⟨_, _⟩, heard, delivered⟩ := Library.bind_ok_inv delivered
      obtain ⟨_, -, delivered⟩ := Library.bind_ok_inv delivered
      cases Library.ok_inj delivered
      exact ⟨rfl, keeps told heard kept⟩
  cases Library.ok_inj ran
  exact there

/-- A packet for no socket is for none after the sockets were told that they may send, and UDP's history stands. -/
private theorem forNone_told {next : p.Sockets} {held : List (Nat × Nat)} {b : List U8}
    (on : PublicUdpOn m set.udp.udp told)
    (none_ : ForNone p.udp.fictionet_layer_udpmemoryMemoryInst set.udp.udp.rows held most b)
    (run : (socketUpper p.tcp p.udp).unblocked set = ok next) :
    PublicUdpOn m next.udp.udp told ∧
      ForNone p.udp.fictionet_layer_udpmemoryMemoryInst next.udp.udp.rows held most b := by
  have free {port} (free : PortFree p.udp.fictionet_layer_udpmemoryMemoryInst set.udp.udp.rows port) :=
    free.aged p.storage.udpLayer.rows (udpSocketUnblocked_aged p.storage.udpLayer run).rows
  refine ⟨?_, none_.imp_right (·.imp_left fun ⟨udp, least, length, sum, port⟩ => ⟨udp, least, length, sum, free port⟩)⟩
  obtain ⟨_, _, _, unblocks, rfl⟩ := StackEffect.socket_unblocked_ran run
  rcases StackEffect.udp_unblock_ran unblocks with rfl | ⟨_, tells, rfl⟩
  · exact on
  · obtain ⟨_, again, on⟩ := on.unblocked
    exact Library.ok_inj (again.symm.trans tells) ▸ on

theorem frame_left (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s.ip l h st)
    (on : PublicUdpOn m set.udp.udp told) (bare : s.link.medium = .Ip)
    (fits : frame.length ≤ s.link.receive_limit.val) (owes : Owes (ipMem p.ip) s.ip.host.icmp owed)
    (room : s.ip.host.icmp.len.val < s.ip.host.icmp.most.val) (spare : Spare owed)
    (is : PlainEcho (netsOf e4) most frame.val ∨
      ForNone p.udp.fictionet_layer_udpmemoryMemoryInst set.udp.udp.rows (netsOf e4) most frame.val ∧
        ErrorsWithin s.ip.host.limit4 9)
    (ran : Stack.deliver_frame p.link.mem p.ip.mem (socketUpper p.tcp p.udp) s set frame = ok (s', set')) :
    OwesNoMore s.last_now set set' ∧ ∃ owed', Left s.ip s'.ip s.last_now frame.val owed owed' := by
  obtain ⟨calls, made, went⟩ := deliver_frame_calls ran
  have hands := link_hands_plain (p := p) bare fits (by rcases is with echo | none_ <;> [exact echo.1.1; exact none_.1.1.1])
  obtain ⟨_, up⟩ := id hands
  unfold frameCalls at made
  rw [up] at made
  simp only [bind_ok, uncurry_apply_pair] at made
  unfold packetCalls at made
  obtain ⟨_, first, made⟩ := StackEffect.RouteTold.of_run (above := socketUpper p.tcp p.udp) made
  rcases is with echo | ⟨none_, within⟩
  · obtain ⟨_, owed', arrives, left⟩ := echo_left atSt owes room spare echo s.last_now
    have tcp : OwesNoMore s.last_now set set' := fun _ kept => upper_kept hands ran arrives unblocked_keeps_owed kept (.inl rfl)
    rw [arrives] at made
    simp only [bind_ok, uncurry_apply_pair] at made
    cases Library.ok_inj made
    cases went with
    | call _ rest => cases rest; exact ⟨tcp, owed', left⟩
  · have other : octet frame.val 9 ≠ 1 := by
      rcases none_.2 with udp | other
      · rw [udp.1]; decide
      · exact fun one => other (by simp [one])
    obtain ⟨_, _, _, arrives, carries, handsUp, answered⟩ :=
      refused_left atSt owes room spare within le_rfl none_.1 other s.last_now
    have refuses {next} (first : StackEffect.RouteTold (socketUpper p.tcp p.udp) s.ip s.last_now set next) :=
      have ⟨on, none_⟩ := first.keeps (P := fun set : p.Sockets => PublicUdpOn m set.udp.udp told ∧
        ForNone p.udp.fictionet_layer_udpmemoryMemoryInst set.udp.udp.rows (netsOf e4) most frame.val) ⟨on, none_⟩
        (forNone_told on none_)
      plain_refused on atSt.inv.cfgOk none_ carries handsUp s.last_now
    have tcp : OwesNoMore s.last_now set set' := fun _ kept => upper_kept hands ran arrives unblocked_keeps_owed kept
      (.inr ⟨_, rfl, rfl, fun first ran kept => by
        obtain ⟨_, _, refuses, -, same⟩ := refuses first
        cases Library.ok_inj (refuses.symm.trans ran)
        rw [same]; exact kept⟩)
    obtain ⟨why, _, refuses, reason, -⟩ := refuses first
    obtain ⟨_, owed', refused, left⟩ := answered why reason
    rw [arrives] at made
    simp only [bind_ok, uncurry_apply_pair] at made
    obtain ⟨error, flag, made⟩ := Library.bind_ok_inv made
    cases Library.ok_inj flag
    obtain ⟨_, refuses', made⟩ := Library.bind_ok_inv made
    cases Library.ok_inj (refuses.symm.trans refuses')
    obtain ⟨_, refused', made⟩ := Library.bind_ok_inv made
    cases Library.ok_inj (refused.symm.trans refused')
    simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at made
    cases Library.ok_inj made
    cases went with
    | call _ rest => cases rest with | call _ rest => cases rest; exact ⟨tcp, owed', left⟩

#print axioms frame_left

end StackAccept
