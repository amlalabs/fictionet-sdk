import StackProofs.Effect.Ingress.RouteTold
import StackProofs.Top.Glue.PollReceiveLoop
import StackProofs.Top.Glue.PollReceiveLoopFrame

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- Ordered native operations on the sockets during one frame delivery. -/
inductive ReceiveUpperRun {S : Type} (upper : Upper S) : S → S → Prop where
  | same {s} : ReceiveUpperRun upper s s
  | unblock {s next} (run : upper.unblocked s = ok next) : ReceiveUpperRun upper s next
  | arrive {s next now record refused} (run : upper.arrive s now record = ok (refused, next)) :
      ReceiveUpperRun upper s next
  | learn {s next lesson} (run : upper.too_big_taken s = ok (lesson, next)) :
      ReceiveUpperRun upper s next
  | trans {s middle out} (first : ReceiveUpperRun upper s middle)
      (next : ReceiveUpperRun upper middle out) : ReceiveUpperRun upper s out

variable {R MB : Usize} {S : Type} {upper : Upper S}
local notation "Ip" => StackDriven.IpState R MB

private theorem error_taken_upper_run {start out : Ip} {before after : S} {now : U64}
    (run : error_taken upper start before now = ok (out, after)) : ReceiveUpperRun upper before after := by
  unfold error_taken at run
  obtain ⟨⟨lesson, learned⟩, took, run⟩ := Library.bind_ok_inv run
  cases lesson with
  | none =>
    cases (Library.ok_pair_inj run).2
    exact .learn took
  | some report =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    cases (Library.ok_pair_inj run).2
    exact .learn took

private theorem deliver_ip_held_upper_run {start out : Ip} {before after : S} {now : U64}
    (run : deliver_ip_held upper start before now = ok (out, after)) : ReceiveUpperRun upper before after := by
  unfold deliver_ip_held at run
  obtain ⟨held, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨delivered, _⟩, handoff, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, learned⟩, error, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  cases (Library.ok_pair_inj run).2
  have follow := error_taken_upper_run error
  cases held with
  | none =>
    cases (Library.ok_pair_inj handoff).1
    exact follow
  | some record =>
    obtain ⟨⟨_, arrived⟩, arrive, handoff⟩ := Library.bind_ok_inv handoff
    obtain ⟨_, _, handoff⟩ := Library.bind_ok_inv handoff
    cases (Library.ok_pair_inj handoff).1
    exact (ReceiveUpperRun.arrive arrive).trans follow

/-- What the transports hear of a packet once they are told of a route that ends. -/
theorem deliver_ip_packet_told_run {start out : Ip} {before told after : S} {now : U64}
    {packet : fictionet_interface_packets.ToIp (Slice U8)} {refusal : Option fictionet_interface_packets.Taken}
    (first : StackEffect.RouteTold upper start now before told)
    (run : deliver_ip_packet upper start before now packet = ok (refusal, out, after)) : ReceiveUpperRun upper told after := by
  unfold deliver_ip_packet at run
  obtain ⟨_, ⟨_, reads, tells⟩, run⟩ := StackEffect.RouteTold.of_run run
  obtain ⟨_, read, tell⟩ := first
  cases Library.ok_inj (read.symm.trans reads)
  cases Library.ok_inj (tell.symm.trans tells)
  obtain ⟨⟨arrival, ip⟩, _, run⟩ := Library.bind_ok_inv run
  cases arrival with
  | Done =>
    obtain ⟨_, unblock, run⟩ := Library.bind_ok_inv run
    have equality := Library.ok_inj run
    cases equality
    exact .unblock unblock
  | Refused why =>
    have equality := Library.ok_inj run
    cases equality
    exact .same
  | Held =>
    obtain ⟨⟨_, _⟩, held, run⟩ := Library.bind_ok_inv run
    have equality := Library.ok_inj run
    cases equality
    exact deliver_ip_held_upper_run held
  | Up record =>
    obtain ⟨err, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, _⟩, arrive, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    cases err with
    | false =>
      have equality := Library.ok_inj run
      cases equality
      exact .arrive arrive
    | true =>
      obtain ⟨⟨_, _⟩, learned, run⟩ := Library.bind_ok_inv run
      have equality := Library.ok_inj run
      cases equality
      exact (ReceiveUpperRun.arrive arrive).trans (error_taken_upper_run learned)

theorem deliver_ip_packet_upper_run {start out : Ip} {before after : S} {now : U64}
    {packet : fictionet_interface_packets.ToIp (Slice U8)} {refusal : Option fictionet_interface_packets.Taken}
    (run : deliver_ip_packet upper start before now packet = ok (refusal, out, after)) :
    ReceiveUpperRun upper before after := by
  have whole := run
  unfold deliver_ip_packet at run
  obtain ⟨_, told, -⟩ := StackEffect.RouteTold.of_run run
  exact (told.keeps (P := ReceiveUpperRun upper before) .same .unblock).trans (deliver_ip_packet_told_run told whole)

/-- Factor the actual native frame return, including held delivery, the
optional path lesson, and notification of unblocked transports. -/
theorem deliver_frame_upper_run {start out : Stack R MB} {before after : S} {frame : Slice U8}
    (run : Stack.deliver_frame upper start before frame = ok (out, after)) :
    ReceiveUpperRun upper before after := by
  unfold Stack.deliver_frame at run
  obtain ⟨⟨arrival, link⟩, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, reached⟩, returned, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  cases (Library.ok_pair_inj run).2
  cases arrival with
  | Done =>
    unfold Stack.link_took at returned
    obtain ⟨_, _, returned⟩ := Library.bind_ok_inv returned
    obtain ⟨_, unblocked, returned⟩ := Library.bind_ok_inv returned
    cases (Library.ok_pair_inj returned).2
    exact .unblock unblocked
  | Refused why =>
    cases (Library.ok_pair_inj returned).2
    exact .same
  | Held =>
    obtain ⟨_, unblocked, returned⟩ := Library.bind_ok_inv returned
    cases (Library.ok_pair_inj returned).2
    exact .unblock unblocked
  | Up packet =>
    obtain ⟨⟨refusal, _, _⟩, delivered, returned⟩ := Library.bind_ok_inv returned
    have reached := deliver_ip_packet_upper_run delivered
    cases refusal with
    | none =>
      cases (Library.ok_pair_inj returned).2
      exact reached
    | some why =>
      unfold Stack.ip_refused at returned
      obtain ⟨_, _, returned⟩ := Library.bind_ok_inv returned
      obtain ⟨_, unblocked, returned⟩ := Library.bind_ok_inv returned
      cases (Library.ok_pair_inj returned).2
      exact reached.trans (.unblock unblocked)

section Device

variable {D TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

private theorem receive_loop_upper_run
    {isIp acquiring : Bool} {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {start : iface.InterfaceOf R MB} {tick : time.Instant} {d : D}
    {before : Socks} {seen : Bool} {result}
    (native : ReceiveLoopRun isIp acquiring driver tcp udp tick start d before seen result)
    (medium : acquiring = false → (isIp = true → start.stack.link.medium = .Ip) ∧
      (isIp = false → start.stack.link.medium = .Ethernet)) :
    ReceiveUpperRun (socketUpper tcp udp) before result.2.2.2 := by
  induction native with
  | stop _ => exact .same
  | @step state reached _ _ _ socks _ _ frame _ _ delivered _ _ ih =>
    rw [deliver_branch_eq isIp acquiring tcp udp state.stack socks frame medium] at delivered
    have sameMedium := (deliver_frame_keeps_fields (socketUpper tcp udp) delivered).2.2
    exact (deliver_frame_upper_run delivered).trans (ih fun active =>
      ⟨fun bare => sameMedium.trans ((medium active).1 bare),
        fun eth => sameMedium.trans ((medium active).2 eth)⟩)

/-- Read all transport operations from the same native receive loop, on
either medium and during IPv4 acquisition. -/
theorem receive_frames_upper_run
    {isIp acquiring : Bool} {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {start final : iface.InterfaceOf R MB} {tick : time.Instant} {d d' : D}
    {before after : Socks} {received : Bool}
    (medium : acquiring = false → (isIp = true → start.stack.link.medium = .Ip) ∧
      (isIp = false → start.stack.link.medium = .Ethernet))
    (run : iface.ingress.InterfaceOf.receive_frames isIp acquiring driver tcp udp start tick d before =
      ok (received, final, d', after)) :
    ReceiveUpperRun (socketUpper tcp udp) before after :=
  receive_loop_upper_run
    ((receive_frames_loop_iff isIp acquiring driver tcp udp tick start d before false _).mp run) medium

end Device

#print axioms receive_frames_upper_run
#print axioms deliver_frame_upper_run

end StackGlue.Poll
