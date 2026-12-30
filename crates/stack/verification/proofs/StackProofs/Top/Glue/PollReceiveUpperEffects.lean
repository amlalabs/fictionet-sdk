import StackProofs.Acceptance.OnMemory
import StackProofs.Effect.Ingress.RouteTold
import StackProofs.Top.Glue.PollReceiveLoop
import StackProofs.Top.Glue.PollReceiveLoopFrame

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

/-- Ordered native operations on the sockets during one frame delivery at the time `now`. -/
inductive ReceiveUpperRun {S : Type} (upper : Upper S) (now : U64) : S → S → Prop where
  | same {s} : ReceiveUpperRun upper now s s
  | unblock {s next} (run : upper.unblocked s = ok next) : ReceiveUpperRun upper now s next
  | arrive {s next record refused} (run : upper.arrive s now record = ok (refused, next)) :
      ReceiveUpperRun upper now s next
  | learn {s next lesson} (run : upper.too_big_taken s = ok (lesson, next)) :
      ReceiveUpperRun upper now s next
  | trans {s middle out} (first : ReceiveUpperRun upper now s middle)
      (next : ReceiveUpperRun upper now middle out) : ReceiveUpperRun upper now s out

variable {im : IpMemory} {S : Type} {upper : Upper S}
local notation "Ip" => StackDriven.IpState im

private theorem error_taken_upper_run {start out : Ip} {before after : S} {now : U64}
    (run : error_taken upper im.mem start before now = ok (out, after)) : ReceiveUpperRun upper now before after := by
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
    (run : deliver_ip_held upper im.mem start before now = ok (out, after)) : ReceiveUpperRun upper now before after := by
  unfold deliver_ip_held at run
  obtain ⟨held, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨delivered, _⟩, handoff, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, error⟩ := Library.bind_ok_inv run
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
    (run : deliver_ip_packet upper im.mem start before now packet = ok (refusal, out, after)) : ReceiveUpperRun upper now told
        after := by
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
    (run : deliver_ip_packet upper im.mem start before now packet = ok (refusal, out, after)) :
    ReceiveUpperRun upper now before after := by
  have whole := run
  unfold deliver_ip_packet at run
  obtain ⟨_, told, -⟩ := StackEffect.RouteTold.of_run run
  exact (told.keeps (P := ReceiveUpperRun upper now before) .same .unblock).trans (deliver_ip_packet_told_run told whole)

/-- Factor the actual native frame return, including held delivery, the
optional path lesson, and notification of unblocked transports. -/
theorem deliver_frame_upper_run {start out : stackOn! lm im} {before after : S} {frame : Slice U8}
    (run : Stack.deliver_frame lm.mem im.mem upper start before frame = ok (out, after)) :
    ReceiveUpperRun upper start.last_now before after := by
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

#print axioms deliver_frame_upper_run

end StackGlue.Poll
