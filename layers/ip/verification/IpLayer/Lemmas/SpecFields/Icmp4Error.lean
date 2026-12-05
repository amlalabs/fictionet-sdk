import Ip.Spec.ProtoSpec

/-! # A named view of `Icmp4ErrorResponse`

`Icmp4ErrorResponse` (RFC 792, RFC 1122 3.2.2) as a structure with one named field per conjunct
of the spec's definition, in the spec's order and with the spec's text, and the two theorems
between them; proofs read the facts by name. -/

set_option autoImplicit false

namespace FictionetSpec.Ip

/-- The facts of `Icmp4ErrorResponse` (RFC 792, RFC 1122 3.2.2), by name. -/
structure Icmp4ErrorResponseFields (ctx : Icmp4ErrorContext) (a : Ipv4Arrival) (cause : Icmp4Cause)
    (out : Ipv4Datagram) (x : Icmp4Message) : Prop where
  trusted : let orig := a.octets
            (V4HeaderTrusted orig ∨ (cause = .headerError .badIhl ∧ V4BadIhlReportable orig))
  router_short_total : let orig := a.octets
                       (ctx.isRouter = true → v4TotalLength orig < v4HeaderLen orig →
                         v4TotalLength orig ≥ 16 ∧ cause = .headerError .badTotalLength)
  not_suppressed : ¬ Icmp4ErrorSuppressed ctx.isRouter ctx.srcIsBroadcast a
  dst_not_directed_broadcast : let orig := a.octets
                               ¬ ctx.host.directedBroadcast (BitVec.ofNat 32 (v4Dst orig))
  src_own : ctx.host.ownAddress out.header.src
  may_send : Ipv4HostMaySend ctx.host false true false out
  whole : Ipv4Whole out
  encodes : (∃ b, Ipv4Encodes out b)
  protocol_icmp : out.header.protocol.toNat = 1
  dst_eq : let orig := a.octets
           out.header.dst = BitVec.ofNat 32 (v4Src orig)
  payload_encodes : Icmp4Encodes x out.payload
  error_for : let orig := a.octets
              Icmp4ErrorFor ctx orig cause x
  quote : let orig := a.octets
          match (generalizing := false) x with
          | .destinationUnreachable _ _ q | .redirect _ _ q | .timeExceeded _ q
          | .parameterProblem _ _ q => Icmp4Quote orig q
          | _ => False

/-- `Icmp4ErrorResponse`, read by name. -/
theorem Icmp4ErrorResponse.fields {ctx : Icmp4ErrorContext} {a : Ipv4Arrival} {cause : Icmp4Cause}
    {out : Ipv4Datagram} {x : Icmp4Message}
    (hview : Icmp4ErrorResponse ctx a cause out x) :
    Icmp4ErrorResponseFields ctx a cause out x := by
  obtain ⟨x_trusted, x_router_short_total, x_not_suppressed, x_dst_not_directed_broadcast,
      x_src_own, x_may_send, x_whole, x_encodes, x_protocol_icmp, x_dst_eq, x_payload_encodes,
      x_error_for, x_quote⟩ := hview
  exact ⟨x_trusted, x_router_short_total, x_not_suppressed, x_dst_not_directed_broadcast,
      x_src_own, x_may_send, x_whole, x_encodes, x_protocol_icmp, x_dst_eq, x_payload_encodes,
      x_error_for, x_quote⟩

/-- `Icmp4ErrorResponse`, from its named facts. -/
theorem Icmp4ErrorResponseFields.spec {ctx : Icmp4ErrorContext} {a : Ipv4Arrival}
    {cause : Icmp4Cause} {out : Ipv4Datagram} {x : Icmp4Message}
    (hview : Icmp4ErrorResponseFields ctx a cause out x) :
    Icmp4ErrorResponse ctx a cause out x := by
  obtain ⟨x_trusted, x_router_short_total, x_not_suppressed, x_dst_not_directed_broadcast,
      x_src_own, x_may_send, x_whole, x_encodes, x_protocol_icmp, x_dst_eq, x_payload_encodes,
      x_error_for, x_quote⟩ := hview
  exact ⟨x_trusted, x_router_short_total, x_not_suppressed, x_dst_not_directed_broadcast,
      x_src_own, x_may_send, x_whole, x_encodes, x_protocol_icmp, x_dst_eq, x_payload_encodes,
      x_error_for, x_quote⟩

end FictionetSpec.Ip
