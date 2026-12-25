import IpLayer.Top.Arrive.Answers
import IpLayer.Top.RefusedCounts
import LinkLayer.Top.BareArrive
import StackProofs.Top.Accept.MessagesWire
import StackProofs.Top.Glue.PollNetTraceIpReceiveRan
import StackProofs.Top.Glue.PollPublicReachedSettingsIpKeeper
import StackProofs.Top.Glue.PollUdpColdWildcardManyIngressLowerRefusal

/-! # How many ICMPv4 errors IP has counted, by the frames that came

On bare IP a frame that is no fragment counts at most one error, and an Echo Request none (`frame_counts`). Of the other calls
only those that give IP a datagram back count any (`quiet_errors`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_ip IpLayerWire IpLayerTop IpLayerMoves
open FictionetSpec.Ip FictionetSpec.Ip.Host
open StackEffect.Tx (ipMem)
open StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
  {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

/-- The frame `f` is not an Echo Request, by its protocol and its ICMP type. -/
def notEcho (f : List U8) : Bool := ¬ (octet f 9 = 1 ∧ octet f 20 = 8)

/-- Only the two calls that give IP a datagram back count errors. -/
theorem quiet_errors (n : Nat) :
    IpQuietKeeper (R := R) (MB := MB) fun ip => ErrorsWithin ip.host.limit4 n := by
  have kept : ∀ {a b : StackEffect.StackIp R MB}, SameFitted a b →
      IpKept (fun ip => ErrorsWithin ip.host.limit4 n) a b := fun same held => by
    dsimp only at held ⊢; rw [same.limit4_eq]; exact held
  exact {
    notice := fun _ ran => kept (SameFitted.of (IpLayerTop.arrive_reads StackDriven.ipMem_laws ran))
    expire := fun ran => kept (SameFitted.of (IpLayerTop.expire_reads StackDriven.ipMem_laws ran))
    unblocked := fun ran => kept (SameFitted.of_reads fun _ => IpLayerTop.unblocked_reads ran)
    lower_progress := fun ran => kept (SameFitted.of (IpLayerTop.lower_progress_reads StackDriven.ipMem_laws ran))
    set_acquiring4 := fun ran => kept (SameFitted.of (IpLayerTop.set_acquiring4_reads StackDriven.ipMem_laws ran))
    emit := fun ran => kept (SameFitted.of (IpLayerTop.emit_reads StackDriven.ipMem_laws ran))
    unsent := fun ran => kept (SameFitted.of (IpLayerTop.unsent_reads StackDriven.ipMem_laws ran))
    want := fun ran => kept (SameFitted.of (IpLayerTop.want_reads StackDriven.ipMem_laws ran))
    wrap := fun ran => kept (SameFitted.of ((IpLayerTop.wrap_reads StackDriven.ipMem_laws ran).mono fun _ _ => IpLayerTop.Wrapped.fitted))
    prepare := fun ran => kept (SameFitted.of (IpLayerTop.prepare_reads StackDriven.ipMem_laws ran))
    path_too_big := fun ran => kept (SameFitted.of (IpLayerTop.path_too_big_reads StackDriven.ipMem_laws ran))
    take_failed_v6 := fun ran held => by
      dsimp only at held ⊢
      rw [show _ = _ from congrArg fictionet_layer_ip.Host.limit4 (ip_take_failed_v6_keeps_now ran)]; exact held
    path_mtu_clock := fun ran => kept (SameFitted.of (IpLayerTop.path_mtu_clock_reads StackDriven.ipMem_laws ran)) }

section Frame

variable {V : Type} {up : Upper V} {u : V} {now : U64} {ip ip' : StackEffect.StackIp R MB} {calls : List (IpCallAt R MB)}
  {n : Nat} {frame : Slice U8}

private theorem lesson_counts {from_ : StackEffect.StackIp R MB} (made : errorTakenCalls up from_ u now = ok calls) (ran : IpCallsRan calls ip ip')
    (within : ErrorsWithin ip.host.limit4 n) : ErrorsWithin ip'.host.limit4 n ∧ ip'.reasm = ip.reasm := by
  unfold errorTakenCalls at made
  obtain ⟨⟨lesson, _⟩, _, made⟩ := Library.bind_ok_inv made
  simp only [uncurry_apply_pair] at made
  cases lesson with
  | none => cases Library.ok_inj made; cases ran; exact ⟨within, rfl⟩
  | some lesson =>
    obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
    cases Library.ok_inj made
    cases ran with
    | call one rest =>
      cases rest
      cases one with
      | pathTooBig run => exact ⟨(quiet_errors n).path_too_big run within, path_too_big_reasm run⟩

/-- The release of a completed IPv6 datagram counts none. -/
private theorem held_counts (made : heldCalls up ip u now = ok calls) (ran : IpCallsRan calls ip ip')
    (six : SlotOf (ipMem R MB) ip.reasm.slots ip.reasm.holding.val .V6) (within : ErrorsWithin ip.host.limit4 n) :
    ErrorsWithin ip'.host.limit4 n := by
  unfold heldCalls at made
  obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
  obtain ⟨⟨_, _⟩, _, made⟩ := Library.bind_ok_inv made
  simp only [uncurry_apply_pair] at made
  obtain ⟨_, learned, made⟩ := Library.bind_ok_inv made
  obtain ⟨⟨_, _⟩, _, made⟩ := Library.bind_ok_inv made
  simp only [uncurry_apply_pair] at made
  obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
  cases Library.ok_inj made
  obtain ⟨_, lesson, last⟩ := ran.split
  obtain ⟨still, same⟩ := lesson_counts learned lesson within
  cases last with
  | call one rest =>
    cases rest
    cases one with
    | release run => exact (release_counts run still).resolve_right fun more => more.2 (by rw [same]; exact six)

private theorem whole_not_fragment (whole : word frame.val 6 % 16384 = 0) :
    ¬ (v4MF (wire frame.val) = true ∨ v4FragmentOffset (wire frame.val) ≠ 0) := by
  obtain ⟨last, first⟩ := whole_ipWire whole
  rintro (more | later)
  · cases last.symm.trans more
  · exact later first

/-- A datagram that a transport refused and that is no ICMP message makes the frame it came in no Echo Request. -/
private theorem refused_not_echo {handed} {why} (answer : WholeAnswer frame.val (.Up handed))
    (back : RfcFormIpReading.ipBackUp why handed) {d which} (reads : refusal_of why = ok (some (d, which)))
    (form : WellFormed4 (wire d.packet.val)) (other : v4Protocol (wire d.packet.val) ≠ 1) : notEcho frame.val = true := by
  have begins : d.packet.val <+: frame.val := by
    cases answer with
    | datagram begins =>
      rcases back with rfl | ⟨_, _, same, rfl⟩
      · cases Library.ok_inj reads; exact begins
      · cases same; cases Library.ok_inj reads; exact begins
    | error => rcases back with rfl | ⟨_, _, same, _⟩ <;> [cases Library.ok_inj reads; cases same]
  obtain ⟨rest, same⟩ := begins
  have long : 9 < d.packet.val.length := by
    have := form.1
    rw [show wire d.packet.val = RfcFormIpReading.ipWire d.packet.val from rfl, ipWire_length] at this
    omega
  rw [show wire d.packet.val = RfcFormIpReading.ipWire d.packet.val from rfl, v4Protocol, byteAt_ipWire] at other
  have ninth : octet frame.val 9 = octet d.packet.val 9 := by
    unfold octet; rw [← same, List.getElem?_append_left long]
  unfold notEcho
  rw [decide_eq_true_eq, ninth]
  exact fun echo => other echo.1

/-- A whole packet counts at most one error, and an Echo Request none. -/
private theorem packet_counts {set : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {packet : fictionet_interface_packets.ToIp (Slice U8)}
    (is : (∃ cast, packet = .Packet (.Ipv4 frame cast)) ∨ ∃ group, packet = .Packet (.Ipv6 frame group))
    (whole : word frame.val 6 % 16384 = 0) (made : packetCalls (socketUpper tcp udp) ip set now packet = ok calls)
    (ran : IpCallsRan calls ip ip') (within : ErrorsWithin ip.host.limit4 n) :
    ErrorsWithin ip'.host.limit4 n ∨ (ErrorsWithin ip'.host.limit4 (n + 1) ∧ notEcho frame.val = true) := by
  unfold packetCalls at made
  obtain ⟨⟨answer, arrived⟩, arrives, made⟩ := Library.bind_ok_inv made
  simp only [uncurry_apply_pair] at made
  have here : ErrorsWithin arrived.host.limit4 n := (SameFitted.of (IpLayerTop.arrive_reads StackDriven.ipMem_laws arrives)).limit4_eq ▸ within
  have said {packet} := arrive_answers (StackDriven.ipMem_laws (R := R) (MB := MB)) (ip := ip) (now := now) (packet := packet)
    (out := (answer, arrived))
  have said : WholeAnswer frame.val answer ∨ FragmentAnswer (ipMem R MB) .V6 (answer, arrived) := by
    rcases is with ⟨cast, rfl⟩ | ⟨group, rfl⟩
    · exact .inl (Or.resolve_right (said (packet := .Ipv4 frame cast) arrives) (whole_not_fragment whole))
    · exact said (packet := .Ipv6 frame group) arrives
  cases answer with
  | Done | Refused =>
    cases Library.ok_inj made
    cases ran with
    | call _ rest => cases rest; exact .inl here
  | Held =>
    obtain ⟨_, held, made⟩ := Library.bind_ok_inv made
    cases Library.ok_inj made
    cases ran with
    | call _ rest =>
      rcases said with said | said | six
      · cases said
      · cases said
      · exact .inl (held_counts held rest six.2 here)
  | Up handed =>
    obtain ⟨error, _, made⟩ := Library.bind_ok_inv made
    obtain ⟨⟨why, _⟩, refuses, made⟩ := Library.bind_ok_inv made
    simp only [uncurry_apply_pair] at made
    obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
    obtain ⟨_, learned, made⟩ := Library.bind_ok_inv made
    cases Library.ok_inj made
    have answered : WholeAnswer frame.val (.Up handed) := said.resolve_right (by rintro (no | no) <;> [cases no; cases no.1])
    cases ran with
    | call _ rest =>
      obtain ⟨mid, refused, last⟩ := rest.split
      have still : ∀ {k}, ErrorsWithin mid.host.limit4 k → ErrorsWithin ip'.host.limit4 k := fun held => by
        cases error with
        | false => cases Library.ok_inj learned; cases last; exact held
        | true => exact (lesson_counts learned last held).1
      cases why with
      | none => cases refused; exact .inl (still here)
      | some why =>
        cases refused with
        | call one rest =>
          cases rest
          cases one with
          | refused run =>
            refine (refused_counts run here).imp still fun ⟨more, _, _, reads, form, other⟩ => ⟨still more, ?_⟩
            exact refused_not_echo answered (socket_arrive_refusal_holds tcp udp refuses) reads form other

/-- **A frame that is no fragment** counts at most one error, and an Echo Request none. -/
theorem frame_counts {s s' : Stack R MB} {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (bare : s.link.medium = .Ip) (whole : word frame.val 6 % 16384 = 0)
    (ran : Stack.deliver_frame (socketUpper tcp udp) s set frame = ok (s', set')) (within : ErrorsWithin s.ip.host.limit4 n) :
    ErrorsWithin s'.ip.host.limit4 n ∨ (ErrorsWithin s'.ip.host.limit4 (n + 1) ∧ notEcho frame.val = true) := by
  obtain ⟨calls, made, ran⟩ := deliver_frame_calls ran
  generalize s'.ip = after at ran ⊢
  unfold frameCalls at made
  obtain ⟨⟨answer, _⟩, arrives, made⟩ := Library.bind_ok_inv made
  simp only [uncurry_apply_pair] at made
  cases answer with
  | Up packet =>
    have up := (Library.ok_pair_inj ((LinkLayerTop.bare_arrive_eq _ bare _ _).symm.trans arrives)).1
    dsimp only at up
    refine packet_counts ?_ whole made ran within
    split at up
    · cases hhead : frame.val.head? with
      | none => rw [hhead] at up; cases up
      | some first =>
        rw [hhead] at up
        dsimp only at up
        split at up
        · cases up; exact .inl ⟨_, rfl⟩
        · split at up
          · cases up; exact .inr ⟨_, rfl⟩
          · cases up
    · cases up
  | Done =>
    obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
    cases Library.ok_inj made
    cases ran with
    | call one rest =>
      cases rest
      cases one with
      | unblocked run => exact .inl ((quiet_errors n).unblocked run within)
  | Held | Refused => cases Library.ok_inj made; cases ran; exact .inl within

end Frame

#print axioms frame_counts

end StackAccept
