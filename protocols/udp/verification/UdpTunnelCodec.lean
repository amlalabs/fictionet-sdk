import FictionetProtoUdp
import Udp.Spec.TunnelExt
import UdpContext

/-! # UDP zero-checksum tunnel contract and keepalive recommendations

Soundness of the translated `protocols/udp/src/datagram.rs` tunnel-mode checks
and writers against the two rules of `UdpTunnelExtSpec` (RFC 6936 section 5;
RFC 8085 section 3.4.1):

* `tunnel_requirements_permitted_rfc` (`Udp.TunnelRequirements`): on IPv6,
  `datagram::zero_checksum_permitted` returns `true` iff the destination port is
  configured with a `Udp.TunnelMode` whose `assessment` satisfies
  `Udp.TunnelRequirements`.
* `tunnel_recommendations_keepalive_rfc` (`Udp.TunnelRecommendations`): when an
  enabled IPv6 tunnel mode satisfies `Udp.TunnelRecommendations` with control
  feedback and checksum fallback, `datagram::write_recommended` emits both the
  zero-checksum keepalive (`Checksum::Omitted`, `ChecksumRequirement::Default`)
  and the calculated-checksum keepalive (`Checksum::Computed`,
  `ChecksumRequirement::Required`), while `datagram::may_omit_checksum` forbids
  checksum omission whenever `ChecksumRequirement::Required` is set. -/

open Aeneas Aeneas.Std Result fictionet_proto_udp

set_option autoImplicit false

namespace UdpTunnelCodec

set_option quotPrecheck false in
/-- The spec's octets for translated octets: the same bits. -/
local notation:max "octs " l:max => List.map (fun b : U8 => (⟨b.bv⟩ : UInt8)) l

set_option quotPrecheck false in
/-- The translated addresses match the spec's: same family, same octets. -/
local notation:max "same " a:max addrs:max =>
  match a, addrs with
  | datagram.Addresses.V4 s d, Udp.IpAddrs.v4 s' d' _ _ => octs s.val = s' ∧ octs d.val = d'
  | datagram.Addresses.V6 s d, Udp.IpAddrs.v6 s' d' _ _ => octs s.val = s' ∧ octs d.val = d'
  | _, _ => False

/-- RFC 6936 section 4 items 5-6 and section 5 items 3-5; RFC 8085 3.4.1:
for IPv6 packets (`ctx.addrs.isV6 = true`), `datagram::zero_checksum_permitted`
returns `true` iff the destination port is enabled with a `Udp.TunnelMode`
whose `assessment` satisfies `Udp.TunnelRequirements`. -/
theorem tunnel_requirements_permitted_rfc (T : Type) (inst : datagram.ReceiveTunnels T) (t : T)
    (a : datagram.Addresses) (ctx : Udp.RecvCtx)
    (ha : same a ctx.addrs) (hv6 : ctx.addrs.isV6 = true) (dst : Std.U16)
    (he : ∀ p : Std.U16, inst.port_enabled t p = ok (ctx.tunnelPorts.modeAt p.val).isSome) :
    ∃ b, datagram.zero_checksum_permitted inst a dst t = ok b ∧
      (b = true ↔ ∃ m, ctx.tunnelPorts.modeAt dst.val = some m ∧
        Udp.TunnelRequirements m.assessment) := by
  obtain ⟨b, hb, hiff⟩ := UdpContext.zero_checksum_permitted_rfc T inst t a ctx ha dst he
  refine ⟨b, hb, ?_⟩
  rw [hiff]
  unfold Udp.ZeroChecksumPermitted Udp.TunnelEnabled
  simp only [hv6, Bool.true_eq_false, false_or]
  cases hm : ctx.tunnelPorts.modeAt dst.val with
  | none => simp
  | some m =>
    simp only [Option.isSome_some, Option.some.injEq, true_iff]
    exact ⟨m, rfl, m.requirements⟩

#print axioms tunnel_requirements_permitted_rfc

/-- RFC 6936 section 4 item 4 and section 5 items 2, 6, 7: when an IPv6 tunnel
mode `m` enabled on `dst` satisfies `Udp.TunnelRecommendations` with control
feedback and checksum fallback, `m.assessment` provides transport-layer
integrity verification and both zero-checksum and calculated-checksum
keepalives, `datagram::write_recommended` succeeds with `Udp.EncodesRecommended`
on the zero-checksum keepalive (`Checksum::Omitted`, `Default`),
`datagram::may_omit_checksum` returns `false` under `Required`, and
`datagram::write_recommended` succeeds with `Udp.EncodesRecommended` on the
calculated-checksum keepalive (`Checksum::Computed`, `Required`). -/
theorem tunnel_recommendations_keepalive_rfc (T : Type) (inst : datagram.SendTunnels T) (t : T)
    (sctx : datagram.SendContext) (route : Slice (Std.Array U8 16#usize))
    (segLeft : Usize) (src dst : Std.U16) (o : Slice U8)
    (ctx : Udp.SendCtx) (m : Udp.TunnelMode) (id : String → Std.U32)
    (ha : same sctx.addresses ctx.addrs)
    (hv6 : ctx.addrs.isV6 = true)
    (hroute : route.val.map (fun a => octs a.val) = ctx.route.map Subtype.val)
    (hseg : segLeft.val = ctx.routeSegmentsLeft)
    (hv4 : (match sctx.ipv4_checksum with | .On => false | .Off => true) = ctx.checksumOff)
    (hdef : sctx.require_checksum = .Default)
    (hnreq : ctx.requireChecksum = false)
    (hsm : ctx.tunnelPorts.modeAt dst.val = some m)
    (hrm : ctx.receiverTunnelPorts.modeAt dst.val = some m)
    (hrec : Udp.TunnelRecommendations m.assessment)
    (hcf : m.assessment.controlFeedback = true)
    (hfb : m.assessment.canFallBackToChecksum = true)
    (hroom : Udp.headerLen ≤ o.length)
    (hfits : Udp.Datagram.Fits ⟨src.val, dst.val, octs (o.val.drop Udp.headerLen)⟩)
    (hnz : src.val ≠ 0)
    (hsend : ∀ p : Std.U16, inst.sender_protocol t p =
      ok ((ctx.tunnelPorts.modeAt p.val).map fun m => id m.assessment.protocol))
    (hrecv : ∀ p : Std.U16, inst.receiver_protocol t p =
      ok ((ctx.receiverTunnelPorts.modeAt p.val).map fun m => id m.assessment.protocol))
    (hinj : ∀ m₁ m₂,
      (ctx.tunnelPorts.modeAt src.val = some m₁ ∨
        ctx.tunnelPorts.modeAt dst.val = some m₁) →
      ctx.receiverTunnelPorts.modeAt dst.val = some m₂ →
      (id m₁.assessment.protocol = id m₂.assessment.protocol ↔
        m₁.assessment.protocol = m₂.assessment.protocol)) :
    m.assessment.additionalIntegrityVerification = true ∧
    m.assessment.keepalivesWithZeroChecksum = true ∧
    m.assessment.keepalivesWithChecksum = true ∧
    (∃ o0, datagram.write_recommended inst sctx route segLeft t
        ⟨src, dst, .Omitted⟩ o = ok (true, o0) ∧
      Udp.EncodesRecommended ctx
        ⟨src.val, dst.val, octs (o.val.drop Udp.headerLen)⟩ (octs o0.val)) ∧
    datagram.may_omit_checksum inst { sctx with require_checksum := .Required } t src dst =
      ok false ∧
    (∃ o1, datagram.write_recommended inst { sctx with require_checksum := .Required }
        route segLeft t ⟨src, dst, .Computed⟩ o = ok (true, o1) ∧
      Udp.EncodesRecommended { ctx with requireChecksum := true }
        ⟨src.val, dst.val, octs (o.val.drop Udp.headerLen)⟩ (octs o1.val)) := by
  have hint : m.assessment.additionalIntegrityVerification = true := hrec.1
  obtain ⟨hka0, hka1⟩ := hrec.2.2 hcf hfb
  have hreq_eq : (match sctx.require_checksum with | .Default => false | .Required => true) =
      ctx.requireChecksum := by
    rw [hdef, hnreq]
  have homit_ok : Udp.MayOmitChecksum ctx src.val dst.val := by
    unfold Udp.MayOmitChecksum
    exact ⟨hnreq, Or.inr ⟨hv6, m, m, Or.inr hsm, hrm, rfl⟩⟩
  obtain ⟨w0, o0, hw0, hiff0, henc0, -⟩ :=
    UdpContext.write_recommended_rfc T inst t sctx route segLeft ⟨src, dst, .Omitted⟩ o ctx id
      ha hroute hseg hv4 hreq_eq hsend hrecv hinj
  have hw0_true : w0 = true := hiff0.mpr ⟨hroom, hfits, hnz, fun _ => homit_ok⟩
  subst hw0_true
  have hmay_req : datagram.may_omit_checksum inst
      { sctx with require_checksum := .Required } t src dst = ok false := by
    simp [datagram.may_omit_checksum]
  obtain ⟨w1, o1, hw1, hiff1, henc1, -⟩ :=
    UdpContext.write_recommended_rfc T inst t { sctx with require_checksum := .Required }
      route segLeft ⟨src, dst, .Computed⟩ o { ctx with requireChecksum := true } id
      ha hroute hseg hv4 rfl hsend hrecv hinj
  have hw1_true : w1 = true := hiff1.mpr ⟨hroom, hfits, hnz, fun h => by cases h⟩
  subst hw1_true
  exact ⟨hint, hka0, hka1, ⟨o0, hw0, henc0 rfl⟩, hmay_req, ⟨o1, hw1, henc1 rfl⟩⟩

#print axioms tunnel_recommendations_keepalive_rfc

end UdpTunnelCodec
