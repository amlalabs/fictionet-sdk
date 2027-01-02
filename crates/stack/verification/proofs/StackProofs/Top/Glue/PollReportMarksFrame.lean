import StackProofs.Top.Glue.FrameTold
import StackProofs.Top.Glue.PollReportMarks
import StackProofs.Top.Glue.PollPublicPollJoinRxDeliver
import StackProofs.Top.Glue.SocketUdpArrival

/-! # The mark a delivered frame leaves on the sockets

A record for TCP marks the sockets, whatever TCP makes of it. A record for UDP marks them when UDP hands
something up for it. The rest of the delivery clears no mark. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open Machines.Calls
open StackDriven.Prepare (ipTakes linkTold ipLearns networkTakes transportsTakes)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {TM UM TE UE B G C O U P Rows Addr : Type}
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
the pair of the transports hands something up for it. One for TCP leaves the entries. -/
theorem socket_arrive_marks {before after : Socks} {now : U64} {record : Above} {refusal}
    (run : (socketUpper tcp udp).arrive before now record = ok (refusal, after)) :
    SocketMarksKept before after ∧
      (protocolOf record = ok fictionet_layer_tcp.PROTOCOL → after.arrived_changed = true ∧ SocketsKept before after) ∧
      ∀ {turn chosen holder y pair}, (transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst
        udp.fictionet_layer_udpmemoryMemoryInst).arrive ⟨before.tcp.host, fictionet_layer_tcp.PROTOCOL,
          before.udp.udp, fictionet_layer_udp.PROTOCOL, turn, chosen, holder⟩ now record = ok (.Up y, pair) →
        after.arrived_changed = true := by
  have whole := run
  change sockets.SocketSet.Insts.Fictionet_stackUpper.arrive tcp udp before now record = _ at run
  unfold sockets.SocketSet.Insts.Fictionet_stackUpper.arrive at run
  obtain ⟨number, routed, run⟩ := Library.bind_ok_inv run
  split at run
  · have marks : after.arrived_changed = true ∧ SocketsKept before after := by
      unfold sockets.tcp.TcpSockets.mark_input at run
      rw [Std.bind_ok] at run
      obtain ⟨_, pending, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨answer, _⟩, _, run⟩ := Library.bind_ok_inv run
      split at pending <;> cases Library.ok_inj pending <;>
        cases answer <;> (obtain ⟨_, rfl⟩ := Library.ok_pair_inj run; exact ⟨rfl, ⟨fun _ => rfl, fun _ => rfl, id⟩, rfl, rfl⟩)
    exact ⟨marks.2.toSocketMarksKept, fun _ => marks, fun _ => marks.1⟩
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

theorem too_big_taken_kept {before after : Socks} {lesson}
    (run : (socketUpper tcp udp).too_big_taken before = ok (lesson, after)) : SocketsKept before after := by
  change sockets.SocketSet.Insts.Fictionet_stackUpper.too_big_taken tcp udp before = _ at run
  unfold sockets.SocketSet.Insts.Fictionet_stackUpper.too_big_taken at run
  obtain ⟨⟨first, _⟩, _, run⟩ := Library.bind_ok_inv run
  cases first with
  | some => obtain ⟨_, rfl⟩ := Library.ok_pair_inj run; exact ⟨⟨id, id, id⟩, rfl, rfl⟩
  | none =>
    obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj run; exact ⟨⟨id, id, id⟩, rfl, rfl⟩

theorem error_taken_kept {ip ip' : StackDriven.IpState im} {now : U64} {before after : Socks}
    (run : error_taken (socketUpper tcp udp) im.mem ip before now = ok (ip', after)) : SocketsKept before after := by
  unfold fictionet_stack.error_taken at run
  obtain ⟨⟨lesson, next⟩, taken, run⟩ := Library.bind_ok_inv run
  have kept := too_big_taken_kept taken
  cases lesson with
  | none => obtain ⟨_, rfl⟩ := Library.ok_pair_inj run; exact kept
  | some =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj run; exact kept

/-- The sockets got the one record that `hands` names, or none. No other step cleared a mark or wrote an entry. -/
def SocketsGiven (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (hands : Above → Prop) (now : U64) (before after : Socks) : Prop :=
  (∀ record, ¬ hands record) ∧ SocketsKept before after ∨
    ∃ record refusal mid, hands record ∧ (socketUpper tcp udp).arrive before now record = ok (refusal, mid) ∧
      SocketsKept mid after

theorem SocketsGiven.then {hands : Above → Prop} {now : U64} {a b c : Socks} (given : SocketsGiven tcp udp hands now a b)
    (kept : SocketsKept b c) : SocketsGiven tcp udp hands now a c :=
  given.imp (.imp_right (·.trans kept)) fun ⟨_, _, _, handed, gave, first⟩ => ⟨_, _, _, handed, gave, first.trans kept⟩

/-- What IP hands up of a packet is given to the sockets, once they are told of a route that ends (`told`). -/
private theorem deliver_ip_packet_given {ip ip' : StackDriven.IpState im} {before told after : Socks} {now : U64}
    {packet : fictionet_interface_packets.ToIp (Slice U8)} {refusal}
    (first : StackEffect.RouteTold (socketUpper tcp udp) ip now before told)
    (run : deliver_ip_packet (socketUpper tcp udp) im.mem ip before now packet = ok (refusal, ip', after)) :
    SocketsGiven tcp udp (HandedIn (ipTakes im) ip now packet) now told after := by
  unfold deliver_ip_packet at run
  replace run := (first.goes_on _).symm.trans run
  obtain ⟨⟨answer, got⟩, arrived, run⟩ := Library.bind_ok_inv run
  have sole {record} (handed : HandedIn (ipTakes im) ip now packet record) :
      answer = .Up record ∨ answer = .Held ∧ (ipTakes im).held got = ok (some record) := by
    obtain ⟨_, _, again, handed⟩ := handed
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (arrived.symm.trans again)
    exact handed
  cases answer with
  | Done =>
    obtain ⟨_, told, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    exact .inl ⟨fun _ handed => by simpa using sole handed, unblocked_kept told⟩
  | Refused =>
    cases Library.ok_inj run
    exact .inl ⟨fun _ handed => by simpa using sole handed, .refl _⟩
  | Up record =>
    obtain ⟨isError, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, _⟩, gave, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    refine .inr ⟨record, _, _, ⟨_, _, arrived, .inl rfl⟩, gave, ?_⟩
    cases isError with
    | false => cases Library.ok_inj run; exact .refl _
    | true =>
      obtain ⟨⟨_, _⟩, taught, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run; exact error_taken_kept taught
  | Held =>
    obtain ⟨⟨_, _⟩, through, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    unfold deliver_ip_held at through
    obtain ⟨record, held, through⟩ := Library.bind_ok_inv through
    obtain ⟨⟨_, _⟩, gave, through⟩ := Library.bind_ok_inv through
    obtain ⟨_, _, taught⟩ := Library.bind_ok_inv through
    have kept := error_taken_kept taught
    cases record with
    | none =>
      cases Library.ok_inj gave
      refine .inl ⟨fun _ handed => ?_, kept⟩
      rcases sole handed with same_ | ⟨_, again⟩
      · cases same_
      · cases Library.ok_inj (held.symm.trans again)
    | some record =>
      obtain ⟨⟨_, _⟩, ran, gave⟩ := Library.bind_ok_inv gave
      obtain ⟨_, _, gave⟩ := Library.bind_ok_inv gave
      cases Library.ok_inj gave
      exact .inr ⟨record, _, _, ⟨_, _, arrived, .inr ⟨rfl, held⟩⟩, ran, kept⟩

/-- Link with IP hands up in an arrival what IP hands up of the packet Link took out of the frame. -/
private theorem network_handedIn {link : lm.State} {ip : StackDriven.IpState im} {pending} {now : U64}
    {frame : Slice U8} {record : Above} :
    HandedIn (networkTakes lm im) ⟨link, ip, pending⟩ now { bytes := frame } record ↔
      ∃ packet link', lm.takes.arrive link now { bytes := frame } = ok (.Up packet, link') ∧
        HandedIn (ipTakes im) ip now packet record := by
  constructor
  · rintro ⟨_, _, run, handed⟩
    cases chain_arrive_effect.1 run with
    | done | refused | held => rcases handed with h | ⟨h, _⟩ <;> cases h
    | @up packet answer _ _ _ _ _ lower upper settled taught =>
      refine ⟨packet, _, lower, answer, _, upper, ?_⟩
      simp only [layer.teach, Std.bind_ok, uncurry_apply_pair,
        fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLearnsNoLesson.learned] at taught
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj taught
      cases answer with
      | Up => rcases handed with h | ⟨h, _⟩ <;> cases h; exact .inl rfl
      | Held => rcases handed with h | ⟨_, held⟩; · cases h
                exact .inr ⟨rfl, held⟩
      | Done | Refused => rcases handed with h | ⟨h, _⟩ <;> cases h
  · rintro ⟨_, link', lower, answer, ip', upper, handed⟩
    refine ⟨arriveAnswer answer, ⟨link', ip', pending⟩, chain_arrive_effect.2 (.up (l₂ := link') lower upper ?_ (by
      simp only [layer.teach, Std.bind_ok, uncurry_apply_pair,
        fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLearnsNoLesson.learned])), ?_⟩
    · rcases handed with rfl | ⟨rfl, _⟩ <;> rfl
    · rcases handed with rfl | ⟨rfl, held⟩
      · exact .inl rfl
      · exact .inr ⟨rfl, held⟩

/-- The record that Link with IP hands up of a frame is given to the sockets, as the frame's packet finds them. -/
theorem deliver_frame_given {s next : stackOn! lm im} {before mid after : Socks} {frame : Slice U8}
    (run : Stack.deliver_frame lm.mem im.mem (socketUpper tcp udp) s before frame = ok (next, after))
    (first : FrameTold (socketUpper tcp udp) s frame before mid) (pending) :
    SocketsGiven tcp udp (HandedIn (networkTakes lm im) ⟨s.link, s.ip, pending⟩ s.last_now { bytes := frame }) s.last_now
      mid after := by
  unfold Stack.deliver_frame at run
  obtain ⟨⟨answer, _⟩, lower, run⟩ := Library.bind_ok_inv run
  have first := first.of_link lower
  obtain ⟨⟨_, _⟩, went, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
  have sole {record} (handed : HandedIn (networkTakes lm im) ⟨s.link, s.ip, pending⟩ s.last_now { bytes := frame } record) :
      ∃ packet, answer = .Up packet ∧ HandedIn (ipTakes im) s.ip s.last_now packet record := by
    obtain ⟨packet, _, again, handed⟩ := network_handedIn.1 handed
    exact ⟨packet, (Library.ok_pair_inj (lower.symm.trans again)).1, handed⟩
  cases answer with
  | Done =>
    subst first
    unfold Stack.link_took at went
    obtain ⟨_, _, went⟩ := Library.bind_ok_inv went
    obtain ⟨_, told, went⟩ := Library.bind_ok_inv went
    cases Library.ok_inj went
    exact .inl ⟨fun _ handed => by simpa using sole handed, unblocked_kept told⟩
  | Held =>
    subst first
    obtain ⟨_, told, went⟩ := Library.bind_ok_inv went
    cases Library.ok_inj went
    exact .inl ⟨fun _ handed => by simpa using sole handed, unblocked_kept told⟩
  | Refused =>
    subst first
    cases Library.ok_inj went
    exact .inl ⟨fun _ handed => by simpa using sole handed, .refl _⟩
  | Up packet =>
    obtain ⟨⟨refusal, _, _⟩, packetRun, went⟩ := Library.bind_ok_inv went
    have given : SocketsGiven tcp udp (HandedIn (networkTakes lm im) ⟨s.link, s.ip, pending⟩ s.last_now
        { bytes := frame }) s.last_now mid _ := (deliver_ip_packet_given first packetRun).imp
      (.imp_left fun none_ record handed => by
        obtain ⟨_, same_, handed⟩ := sole handed
        obtain rfl := layer.Arrival.Up.inj same_
        exact none_ record handed)
      fun ⟨_, _, _, handed, rest⟩ => ⟨_, _, _, network_handedIn.2 ⟨_, _, lower, handed⟩, rest⟩
    cases refusal with
    | none => cases Library.ok_inj went; exact given
    | some =>
      unfold Stack.ip_refused at went
      obtain ⟨_, _, went⟩ := Library.bind_ok_inv went
      obtain ⟨_, told, went⟩ := Library.bind_ok_inv went
      cases Library.ok_inj went
      exact SocketsGiven.then given (unblocked_kept told)

/-- A frame delivered clears no mark. -/
theorem deliver_frame_keeps_marks {s next : stackOn! lm im} {before after : Socks} {frame : Slice U8}
    (run : Stack.deliver_frame lm.mem im.mem (socketUpper tcp udp) s before frame = ok (next, after)) :
    SocketMarksKept before after := by
  obtain ⟨_, first⟩ := FrameTold.of_run run
  refine (first.keeps (.refl _) unblocked_kept).toSocketMarksKept.trans ?_
  rcases deliver_frame_given run first .Nothing with ⟨_, kept⟩ | ⟨_, _, _, _, gave, kept⟩
  · exact kept.toSocketMarksKept
  · exact (socket_arrive_marks gave).1.trans kept.toSocketMarksKept

/-- **A delivery that gives TCP a record, or of which UDP hands something up, marks the sockets.** -/
theorem deliver_frame_tells {s next : stackOn! lm im} {before mid after : Socks} {frame : Slice U8} {pending} {record : Above}
    (run : Stack.deliver_frame lm.mem im.mem (socketUpper tcp udp) s before frame = ok (next, after))
    (first : FrameTold (socketUpper tcp udp) s frame before mid)
    (handed : HandedIn (networkTakes lm im) ⟨s.link, s.ip, pending⟩ s.last_now { bytes := frame } record) :
    (protocolOf record = ok fictionet_layer_tcp.PROTOCOL → SocketsMarked after) ∧
      ∀ {turn chosen holder y pair}, (transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst
        udp.fictionet_layer_udpmemoryMemoryInst).arrive ⟨mid.tcp.host, fictionet_layer_tcp.PROTOCOL,
          mid.udp.udp, fictionet_layer_udp.PROTOCOL, turn, chosen, holder⟩ s.last_now record = ok (.Up y, pair) →
        SocketsMarked after := by
  rcases deliver_frame_given run first pending with ⟨none_, _⟩ | ⟨_, _, _, again, gave, kept⟩
  · exact (none_ _ handed).elim
  obtain rfl := handed.unique again
  obtain ⟨-, ofTcp, ofUp⟩ := socket_arrive_marks gave
  exact ⟨fun isTcp => .inl (kept.arrived (ofTcp isTcp).1), fun up => .inl (kept.arrived (ofUp up))⟩

#print axioms deliver_frame_keeps_marks
#print axioms deliver_frame_tells

end StackGlue.Poll
