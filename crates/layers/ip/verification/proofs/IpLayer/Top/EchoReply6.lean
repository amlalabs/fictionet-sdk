import IpLayer.Lemmas.V6.Icmp.V6EchoReply

/-! # When the host answers an ICMPv6 Echo Request, and what it sends (RFC 4443 4.2)

`echoReplySource6` names the address the reply goes from, if there is a reply. `echo_reply6` says for any host
that without one nothing changes, and that otherwise the host sends one Echo Reply with the request's data, unless that is longer than the longest reply the host owes. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire
open FictionetSpec.Ip FictionetSpec.Ip.Host
set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The address the reply to an Echo Request goes from: the address the request was sent to, or, for a group, the
one the host has selected for the requester. A request from `::` or `::1` gets no reply. -/
def echoReplySource6 (request : fictionet_proto_ip.ipv6.Packet) (selected : Option U128) : Option U128 :=
  if request.source = 0#u128 ∨ request.source = 1#u128 then none
  else if multicast6 (natBytes 16 request.destination.val) then selected else some request.destination

/-- The reply carries the request's data, and there is none when it would have more than `most` octets. -/
theorem echo_reply6 (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (header : fictionet_proto_ip.ipv6.Packet) (offset : Usize)
    (request : fictionet_proto_ip.icmp.Echo) (p : Slice U8) {selected : Option U128} {most : Usize}
    (longest : icmp.Icmp.longest mem host.icmp = ok most) (behind : 40 ≤ offset.val)
    (select : Host.source_for6 mem host header.source = ok selected) :
    (echoReplySource6 header selected = none → v6.echo mem host header offset request p = ok host) ∧
    ∀ {own : U128}, echoReplySource6 header selected = some own →
      offset.val + 8 ≤ header.end.val → header.end.val ≤ p.length →
      ∃ data : Slice U8, data.val = p.val.slice (offset.val + 8) header.end.val ∧
        data.length + 8 + offset.val = header.end.val ∧
        (most.val < 48 + data.length → v6.echo mem host header offset request p = ok host) ∧
        ∀ after, 48 + data.length ≤ most.val → v6.send mem host (header.source, own) (.V6EchoReply request)
            (Array.make 3#usize [data, Array.to_slice (Std.Array.empty U8), Array.to_slice (Std.Array.empty U8)]) =
              ok after →
          v6.echo mem host header offset request p = ok after := by
  unfold echoReplySource6
  by_cases bare : header.source = 0#u128 ∨ header.source = 1#u128
  · rw [ite_eq_left bare]
    exact ⟨fun _ => IpLayerV6.v6_echo_silent mem host header offset request p (.inl (by simpa using bare)),
      fun from_ => (nomatch from_)⟩
  have source : ((header.source = 0#u128) || (header.source = 1#u128)) = false := by simpa using bare
  rw [ite_eq_right bare]
  cases group : multicast6 (natBytes 16 header.destination.val) with
  | true =>
    rw [ite_eq_left rfl]
    exact ⟨fun none_ => IpLayerV6.v6_echo_silent mem host header offset request p (.inr ⟨group, none_ ▸ select⟩),
      fun from_ inside fits =>
        IpLayerV6.v6_echo_sends mem host header offset request p longest behind inside fits source (.inl ⟨group, from_ ▸ select⟩)⟩
  | false =>
    rw [ite_eq_right Bool.false_ne_true]
    exact ⟨fun none_ => (nomatch none_), fun from_ inside fits =>
      IpLayerV6.v6_echo_sends mem host header offset request p longest behind inside fits source
        (.inr ⟨group, (Option.some.inj from_).symm⟩)⟩

end IpLayerTop
