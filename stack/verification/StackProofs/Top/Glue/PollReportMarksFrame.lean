import StackProofs.Top.Glue.PollReportMarks
import StackProofs.Top.Glue.PollPublicPollJoinRxDeliver
import StackProofs.Top.Glue.SocketUdpArrival
import StackProofs.Top.Glue.PollReceiveUpperEffects

/-! # The mark a delivered frame leaves on the sockets

A record for TCP marks the sockets, whatever TCP makes of it. A record for UDP marks them when UDP hands
something up for it. The rest of the delivery clears no mark. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Calls
open StackDriven.Prepare (ipTakes linkTakes linkTold ipLearns networkTakes transportsTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Above" => fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
  (fictionet_interface_datagrams.Errored (Slice U8))
local notation "protocolOf" => fictionet_interface_datagrams.Up.Insts.Fictionet_coreLayerRouted.protocol

private theorem arrive_udp_marks {before after : Socks} {now : U64} {record : Above} {refusal}
    (run : sockets.upper.SocketSet.arrive_udp tcp udp before now record = ok (refusal, after)) :
    SocketMarksKept before after := by
  have cold {record : Above} {refusal} (run : sockets.upper.SocketSet.arrive_udp_cold tcp udp before now record =
      ok (refusal, after)) : SocketMarksKept before after := by
    unfold sockets.upper.SocketSet.arrive_udp_cold at run
    obtain ⟨⟨answer, _⟩, _, run⟩ := Library.bind_ok_inv run
    cases answer with
    | Done | Held | Refused => obtain ⟨_, rfl⟩ := Library.ok_pair_inj run; exact ⟨id, id, id⟩
    | Up report =>
      cases report with
      | Icmp =>
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, rfl⟩ := Library.ok_pair_inj run; exact ⟨fun _ => rfl, id, id⟩
      | _ => obtain ⟨_, rfl⟩ := Library.ok_pair_inj run; exact ⟨fun _ => rfl, id, id⟩
  unfold sockets.upper.SocketSet.arrive_udp at run
  cases record with
  | ProbeDue => exact cold run
  | Upward record =>
    cases record with
    | Error => exact cold run
    | Transport =>
      obtain ⟨⟨_, acquiring⟩, _, run⟩ := Library.bind_ok_inv run
      cases acquiring with
      | true => exact cold run
      | false =>
        obtain ⟨⟨answer, _⟩, _, run⟩ := Library.bind_ok_inv run
        cases answer <;>
          (obtain ⟨_, rfl⟩ := Library.ok_pair_inj run; first | exact ⟨id, id, id⟩ | exact ⟨fun _ => rfl, id, id⟩)

/-- A record given to the sockets clears no mark. It leaves the mark of an arrival when it is TCP's, and when
the pair of the transports hands something up for it. -/
theorem socket_arrive_marks {before after : Socks} {now : U64} {record : Above} {refusal}
    (run : (socketUpper tcp udp).arrive before now record = ok (refusal, after)) :
    SocketMarksKept before after ∧
      (protocolOf record = ok fictionet_layer_tcp.PROTOCOL → after.arrived_changed = true) ∧
      ∀ {turn holder y pair}, (transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst
        udp.fictionet_layer_udpmemoryMemoryInst).arrive ⟨before.tcp.host, fictionet_layer_tcp.PROTOCOL,
          before.udp.udp, fictionet_layer_udp.PROTOCOL, turn, holder⟩ now record = ok (.Up y, pair) →
        after.arrived_changed = true := by
  have whole := run
  change sockets.SocketSet.Insts.Fictionet_stackUpper.arrive tcp udp before now record = _ at run
  unfold sockets.SocketSet.Insts.Fictionet_stackUpper.arrive at run
  obtain ⟨number, routed, run⟩ := Library.bind_ok_inv run
  split at run
  · have marks : after.arrived_changed = true ∧ after.tcp.touched = true ∧
        after.tcp.reported = before.tcp.reported := by
      unfold sockets.tcp.TcpSockets.mark_input at run
      rw [Std.bind_ok] at run
      obtain ⟨_, pending, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨answer, _⟩, _, run⟩ := Library.bind_ok_inv run
      split at pending <;> cases Library.ok_inj pending <;>
        cases answer <;> (obtain ⟨_, rfl⟩ := Library.ok_pair_inj run; exact ⟨rfl, rfl, rfl⟩)
    exact ⟨⟨fun _ => marks.1, fun _ => marks.2.1, fun was => marks.2.2.trans was⟩, fun _ => marks.1, fun _ => marks.1⟩
  · rename_i other
    have notTcp : protocolOf record ≠ ok fictionet_layer_tcp.PROTOCOL := fun same =>
      other (Library.ok_inj (routed.symm.trans same))
    split at run
    · rename_i isUdp
      subst isUdp
      refine ⟨arrive_udp_marks run, fun same => (notTcp same).elim, fun up => ?_⟩
      unfold transportsTakes at up
      simp only [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.arrive,
        routed, Std.bind_ok, other, ↓reduceIte] at up
      obtain ⟨⟨answer, _⟩, arrived, up⟩ := Library.bind_ok_inv up
      cases answer with
      | Done | Held | Refused => cases (Library.ok_pair_inj up).1
      | Up report =>
        have whole := (socket_arrive_udp_eq tcp udp before now record _ _ routed arrived).symm.trans whole
        cases report with
        | Icmp =>
          obtain ⟨_, _, whole⟩ := Library.bind_ok_inv whole
          obtain ⟨_, rfl⟩ := Library.ok_pair_inj whole; rfl
        | _ => obtain ⟨_, rfl⟩ := Library.ok_pair_inj whole; rfl
    · rename_i neither
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
      refine ⟨.refl _, fun same => (notTcp same).elim, fun up => ?_⟩
      unfold transportsTakes at up
      simp only [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.arrive,
        routed, Std.bind_ok, other, neither, ↓reduceIte] at up
      cases (Library.ok_pair_inj up).1

private theorem too_big_taken_marks {before after : Socks} {lesson}
    (run : (socketUpper tcp udp).too_big_taken before = ok (lesson, after)) : SocketMarksKept before after := by
  change sockets.SocketSet.Insts.Fictionet_stackUpper.too_big_taken tcp udp before = _ at run
  unfold sockets.SocketSet.Insts.Fictionet_stackUpper.too_big_taken at run
  obtain ⟨⟨first, _⟩, _, run⟩ := Library.bind_ok_inv run
  cases first with
  | some => obtain ⟨_, rfl⟩ := Library.ok_pair_inj run; exact ⟨id, id, id⟩
  | none =>
    obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj run; exact ⟨id, id, id⟩

/-- A frame delivered clears no mark. -/
theorem deliver_frame_keeps_marks {s next : Stack R MB} {before after : Socks} {frame : Slice U8}
    (run : Stack.deliver_frame (socketUpper tcp udp) s before frame = ok (next, after)) :
    SocketMarksKept before after := by
  have ran := deliver_frame_upper_run run
  clear run
  induction ran with
  | same => exact .refl _
  | unblock told => exact unblocked_marks told
  | arrive told => exact (socket_arrive_marks told).1
  | learn told => exact too_big_taken_marks told
  | trans _ _ first next => exact first.trans next

private theorem error_taken_marks {ip ip' : StackDriven.IpState R MB} {now : U64} {before after : Socks}
    (run : error_taken (socketUpper tcp udp) ip before now = ok (ip', after)) : SocketMarksKept before after := by
  unfold fictionet_stack.error_taken at run
  obtain ⟨⟨lesson, next⟩, taken, run⟩ := Library.bind_ok_inv run
  have kept := too_big_taken_marks taken
  cases lesson with
  | none => obtain ⟨_, rfl⟩ := Library.ok_pair_inj run; exact kept
  | some =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj run; exact kept

/-- The record IP hands up in a delivery is given to the sockets, and what follows clears no mark. -/
private theorem deliver_frame_gives {s next : Stack R MB} {before after : Socks} {frame : Slice U8}
    {packet link answer ip} {record : Above}
    (run : Stack.deliver_frame (socketUpper tcp udp) s before frame = ok (next, after))
    (lower : linkTakes.arrive s.link s.last_now { bytes := frame } = ok (.Up packet, link))
    (arrived : (ipTakes R MB).arrive s.ip s.last_now packet = ok (answer, ip))
    (handed : answer = .Up record ∨ answer = .Held ∧ (ipTakes R MB).held ip = ok (some record)) :
    ∃ refusal mid, (socketUpper tcp udp).arrive before s.last_now record = ok (refusal, mid) ∧
      SocketMarksKept mid after := by
  unfold Stack.deliver_frame at run
  obtain ⟨⟨_, _⟩, lower', run⟩ := Library.bind_ok_inv run
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (lower.symm.trans lower')
  obtain ⟨⟨mid, last⟩, went, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
  obtain ⟨⟨refusal, _, given⟩, packetRun, went⟩ := Library.bind_ok_inv went
  suffices ∃ refusal mid, (socketUpper tcp udp).arrive before s.last_now record = ok (refusal, mid) ∧
      SocketMarksKept mid given by
    obtain ⟨_, _, ran, kept⟩ := this
    refine ⟨_, _, ran, kept.trans ?_⟩
    cases refusal with
    | none => cases Library.ok_inj went; exact .refl _
    | some =>
      unfold Stack.ip_refused at went
      obtain ⟨_, _, went⟩ := Library.bind_ok_inv went
      obtain ⟨_, told, went⟩ := Library.bind_ok_inv went
      cases Library.ok_inj went; exact unblocked_marks told
  unfold deliver_ip_packet at packetRun
  obtain ⟨⟨_, _⟩, arrived', packetRun⟩ := Library.bind_ok_inv packetRun
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (arrived.symm.trans arrived')
  rcases handed with rfl | ⟨rfl, held⟩
  · obtain ⟨isError, _, packetRun⟩ := Library.bind_ok_inv packetRun
    obtain ⟨⟨_, got⟩, gave, packetRun⟩ := Library.bind_ok_inv packetRun
    obtain ⟨_, _, packetRun⟩ := Library.bind_ok_inv packetRun
    refine ⟨_, _, gave, ?_⟩
    cases isError with
    | false => cases Library.ok_inj packetRun; exact .refl _
    | true =>
      obtain ⟨⟨_, _⟩, taught, packetRun⟩ := Library.bind_ok_inv packetRun
      cases Library.ok_inj packetRun; exact error_taken_marks taught
  · obtain ⟨⟨_, _⟩, through, packetRun⟩ := Library.bind_ok_inv packetRun
    cases Library.ok_inj packetRun
    unfold deliver_ip_held at through
    obtain ⟨_, held', through⟩ := Library.bind_ok_inv through
    obtain rfl := Library.ok_inj (held.symm.trans held')
    obtain ⟨⟨_, _⟩, gave, through⟩ := Library.bind_ok_inv through
    obtain ⟨⟨_, _⟩, taught, through⟩ := Library.bind_ok_inv through
    obtain ⟨_, _, through⟩ := Library.bind_ok_inv through
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj through
    obtain ⟨⟨_, _⟩, ran, gave⟩ := Library.bind_ok_inv gave
    obtain ⟨_, _, gave⟩ := Library.bind_ok_inv gave
    obtain ⟨rfl, _⟩ := Library.ok_pair_inj gave
    exact ⟨_, _, ran, error_taken_marks taught⟩

/-- Link with IP hands up in an arrival what IP hands up of the packet Link took out of the frame. -/
private theorem network_handedIn {link : StackDriven.LinkState} {ip : StackDriven.IpState R MB} {pending} {now : U64}
    {frame : Slice U8} {record : Above}
    (handed : HandedIn (networkTakes R MB) ⟨link, ip, pending⟩ now { bytes := frame } record) :
    ∃ packet link' answer ip', linkTakes.arrive link now { bytes := frame } = ok (.Up packet, link') ∧
      (ipTakes R MB).arrive ip now packet = ok (answer, ip') ∧
      (answer = .Up record ∨ answer = .Held ∧ (ipTakes R MB).held ip' = ok (some record)) := by
  obtain ⟨a, s', run, handed⟩ := handed
  have ran := chain_arrive_effect.1 run
  cases ran with
  | done | refused | held => rcases handed with h | ⟨h, _⟩ <;> cases h
  | @up packet answer l l₂ l₃ u u₂ lower upper settled taught =>
    refine ⟨packet, l, answer, u, lower, upper, ?_⟩
    simp only [layer.teach, Std.bind_ok, uncurry_apply_pair,
      fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLearnsNoLesson.learned] at taught
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj taught
    cases answer with
    | Up => rcases handed with h | ⟨h, _⟩ <;> cases h; exact .inl rfl
    | Held => rcases handed with h | ⟨_, held⟩; · cases h
              exact .inr ⟨rfl, held⟩
    | Done | Refused => rcases handed with h | ⟨h, _⟩ <;> cases h

/-- **A delivery that gives TCP a record, or of which UDP hands something up, marks the sockets.** -/
theorem deliver_frame_tells {s next : Stack R MB} {before after : Socks} {frame : Slice U8} {pending} {record : Above}
    (run : Stack.deliver_frame (socketUpper tcp udp) s before frame = ok (next, after))
    (handed : HandedIn (networkTakes R MB) ⟨s.link, s.ip, pending⟩ s.last_now { bytes := frame } record) :
    (protocolOf record = ok fictionet_layer_tcp.PROTOCOL → SocketsMarked after) ∧
      ∀ {turn holder y pair}, (transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst
        udp.fictionet_layer_udpmemoryMemoryInst).arrive ⟨before.tcp.host, fictionet_layer_tcp.PROTOCOL,
          before.udp.udp, fictionet_layer_udp.PROTOCOL, turn, holder⟩ s.last_now record = ok (.Up y, pair) →
        SocketsMarked after := by
  obtain ⟨_, _, _, _, lower, arrived, handed⟩ := network_handedIn handed
  obtain ⟨_, _, gave, kept⟩ := deliver_frame_gives run lower arrived handed
  obtain ⟨-, ofTcp, ofUp⟩ := socket_arrive_marks gave
  exact ⟨fun isTcp => .inl (kept.arrived (ofTcp isTcp)), fun up => .inl (kept.arrived (ofUp up))⟩

#print axioms deliver_frame_keeps_marks
#print axioms deliver_frame_tells

end StackGlue.Poll
