import FictionetProtoUdp
import UdpDatagram
import ProtoUdp.Context.Search
import ProtoUdp.Context.Receive
import ProtoUdp.Context.Send

/-! # Context-aware UDP datagram rules against RFC 768, 1122, 2131, 6936, 8085 and 8200

The context-aware codec functions of `crates/protocols/udp/src/datagram.rs`, each
stated directly against `rfc/udp` (`UdpProtoSpec`) with no intermediate
definitions in any theorem statement:

* `tunnel_enabled_rfc`: `tunnel_enabled` is `Udp.TunnelEnabled` (RFC 8200 8.1;
  RFC 6936 section 4, items 3 and 6).
* `zero_checksum_permitted_rfc`: `zero_checksum_permitted` is
  `Udp.ZeroChecksumPermitted` (RFC 768; RFC 8200 8.1; RFC 6936 section 4,
  items 5 and 6).
* `zero_checksum_addresses_valid_rfc`: `zero_checksum_addresses_valid` is
  `Udp.ZeroChecksumAddressesValid` (RFC 8085 3.4.1).
* `zero_checksum_error_rfc`: `is_zero_checksum_error` is
  `Udp.ZeroChecksumError` (RFC 8200 8.1; RFC 6936 section 4, item 8).
* `specific_destination_valid_rfc`: `specific_destination_valid` is
  `Udp.SpecificDestinationValid` and `Udp.IpDelivery` (RFC 1122 3.2.1.3 and
  4.1.3.5; RFC 2131 2).
* `receive_rfc`: `receive` meets `Udp.Receive` and `Udp.ReceiveRecommended`,
  producing `Udp.AcceptAllowed` on acceptance and `Udp.RejectAllowed` (with
  no acceptance allowed) on rejection across all 8 rejection reasons.
* `may_omit_checksum_rfc`: `may_omit_checksum` is `Udp.MayOmitChecksum`
  (RFC 768; RFC 1122 4.1.3.4; RFC 8200 8.1; RFC 6936 section 4 items 3-4,
  section 5 item 1).
* `write_recommended_rfc`: `write_recommended` meets `Udp.EncodesRecommended`
  (RFC 8085 5.1, RFC 8200 4.4 and 8.1, `Udp.MayOmitChecksum`, `Udp.Encodes`,
  `Udp.Datagram.Fits`).
* `quote_originated_rfc`: `quote_originated` is `Udp.IcmpQuote.Originated`
  (RFC 6936 section 4, item 10).
* `icmp_act_allowed_rfc`: `icmp_act_allowed` meets `Udp.IcmpActAllowed`
  (RFC 6936 section 4, item 10). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_proto_udp

namespace UdpContext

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

set_option quotPrecheck false in
/-- Map a specific destination to the spec's `Option Udp.Bytes`. -/
local notation:max "specSd " sd:max =>
  match sd with
  | none => (none : Option Udp.Bytes)
  | some (.V4 x) => some (octs x.val)
  | some (.V6 x) => some (octs x.val)

set_option quotPrecheck false in
/-- Map a translated `ReceiveError` to the spec's `Udp.RecvError`. -/
local notation:max "specErr " e:max =>
  match e with
  | datagram.ReceiveError.TruncatedHeader => Udp.RecvError.truncatedHeader
  | datagram.ReceiveError.LengthBelowMinimum => Udp.RecvError.lengthBelowMinimum
  | datagram.ReceiveError.LengthExceedsPayload => Udp.RecvError.lengthExceedsPayload
  | datagram.ReceiveError.ChecksumMismatch => Udp.RecvError.checksumMismatch
  | datagram.ReceiveError.ZeroChecksumIpv6 => Udp.RecvError.zeroChecksumIPv6
  | datagram.ReceiveError.ZeroChecksumAddresses => Udp.RecvError.zeroChecksumAddresses
  | datagram.ReceiveError.NoChecksumRefused => Udp.RecvError.noChecksumRefused
  | datagram.ReceiveError.InvalidSource => Udp.RecvError.invalidSource

set_option quotPrecheck false in
/-- Map a translated `Received` datagram to `Udp.Delivered`. -/
local notation:max "specDel " d:max ctx:max =>
  Udp.Delivered.mk
    (Option.map (fun p : Std.U16 => p.val) (datagram.Received.source_port d))
    (datagram.Received.destination_port d).val
    (octs (datagram.Received.data d).val)
    (Udp.RecvCtx.addrs ctx)
    (datagram.Received.checksummed d)
    (specSd (datagram.Received.specific_destination d))

set_option quotPrecheck false in
/-- Map a translated `ReceiveOutcome` to `Udp.Outcome`. -/
local notation:max "specOut " o:max ctx:max =>
  match o with
  | datagram.ReceiveOutcome.Accept d => Udp.Outcome.accept (specDel d ctx)
  | datagram.ReceiveOutcome.Reject r =>
      Udp.Outcome.reject (specErr (datagram.Rejection.error r))
        (datagram.Rejection.logged r) (datagram.Rejection.zero_checksum_logged r)

private theorem same_isV6 {a : datagram.Addresses} {addrs : Udp.IpAddrs} (ha : same a addrs) :
    (match a with | .V4 _ _ => false | .V6 _ _ => true) = addrs.isV6 := by
  cases a <;> cases addrs <;> simp_all [Udp.IpAddrs.isV6]

/-! ## Tunnel port range lookup (`Udp.TunnelEnabled`) -/

/-- `tunnel_enabled` decides `Udp.TunnelEnabled` (RFC 8200 8.1; RFC 6936
section 4, items 3 and 6): a port is enabled iff it falls within one of the
configured tunnel port ranges. -/
theorem tunnel_enabled_rfc (entries : Slice datagram.TunnelRange)
    (ports : Udp.TunnelPorts) (port : Std.U16)
    (hr : List.Forall₂ (fun r e => r.low.val = e.low ∧ r.high.val = e.high)
      entries.val ports.entries) :
    ∃ b, datagram.tunnel_enabled entries port = ok b ∧
      (b = true ↔ Udp.TunnelEnabled ports port.val) :=
  tunnel_enabled_core entries ports port hr

/-! ## Zero-checksum predicates (`ZeroChecksumPermitted`, `ZeroChecksumAddressesValid`,
`ZeroChecksumError`) -/

/-- `zero_checksum_permitted` decides `Udp.ZeroChecksumPermitted` (RFC 768;
RFC 8200 8.1; RFC 6936 section 4, items 5 and 6). -/
theorem zero_checksum_permitted_rfc (T : Type) (inst : datagram.ReceiveTunnels T) (t : T)
    (a : datagram.Addresses) (ctx : Udp.RecvCtx) (ha : same a ctx.addrs) (dst : Std.U16)
    (he : ∀ p : Std.U16, inst.port_enabled t p = ok (ctx.tunnelPorts.modeAt p.val).isSome) :
    ∃ b, datagram.zero_checksum_permitted inst a dst t = ok b ∧
      (b = true ↔ Udp.ZeroChecksumPermitted ctx dst.val) :=
  zero_checksum_permitted_core T inst t a ctx ha dst he

/-- `zero_checksum_addresses_valid` decides `Udp.ZeroChecksumAddressesValid`
(RFC 8085 3.4.1). -/
theorem zero_checksum_addresses_valid_rfc (T : Type) (inst : datagram.ReceiveTunnels T) (t : T)
    (a : datagram.Addresses) (ctx : Udp.RecvCtx) (ha : same a ctx.addrs) (dst : Std.U16)
    (hav : ∀ p : Std.U16, inst.addresses_valid t p a =
      ok ((ctx.tunnelPorts.modeAt p.val).any fun m => m.addressesValid ctx.addrs)) :
    ∃ b, datagram.zero_checksum_addresses_valid inst a dst t = ok b ∧
      (b = true ↔ Udp.ZeroChecksumAddressesValid ctx dst.val) :=
  zero_checksum_addresses_valid_core T inst t a ctx ha dst hav

/-- `is_zero_checksum_error` decides `Udp.ZeroChecksumError` (RFC 8200 8.1;
RFC 6936 section 4, item 8). -/
theorem zero_checksum_error_rfc (T : Type) (inst : datagram.ReceiveTunnels T) (t : T)
    (s : Slice U8) (a : datagram.Addresses) (ctx : Udp.RecvCtx) (ha : same a ctx.addrs)
    (he : ∀ p : Std.U16, inst.port_enabled t p = ok (ctx.tunnelPorts.modeAt p.val).isSome) :
    ∃ b, datagram.is_zero_checksum_error inst s a t = ok b ∧
      (b = true ↔ Udp.ZeroChecksumError ctx (octs s.val)) :=
  zero_checksum_error_core T inst t s a ctx ha he

/-! ## Specific-destination delivery (`Udp.SpecificDestinationValid`, `Udp.IpDelivery`) -/

private theorem contains_v4_spec (addrs : Slice addresses.Address) (target : Std.Array U8 4#usize) :
    datagram.contains_v4 addrs target ⦃ b =>
      b = true ↔ octs target.val ∈
        addrs.val.map (fun x => match x with | .V4 a => octs a.val | .V6 a => octs a.val) ⦄ := by
  obtain ⟨b, hrun, hiff⟩ := contains_v4_run_spec addrs target
  rw [ProtoUdpEffect.contains_v4_of_run hrun, WP.spec_ok]
  exact hiff

/-- `specific_destination_valid` decides both `Udp.SpecificDestinationValid`
and `Udp.IpDelivery` (RFC 1122 3.2.1.3 and 4.1.3.5; RFC 2131 2). -/
theorem specific_destination_valid_rfc (a : datagram.Addresses) (bk : datagram.BroadcastKind)
    (sd : Option addresses.Address) (iface : Slice addresses.Address)
    (ctx : Udp.RecvCtx)
    (ha : same a ctx.addrs)
    (hbk : (match bk with | .Other => false | .DirectedBroadcast => true) =
      ctx.destinationIsBroadcast)
    (hsd : specSd sd = ctx.specificDestination)
    (hif : ctx.interfaceAddresses =
      iface.val.map fun x => match x with | .V4 b => octs b.val | .V6 b => octs b.val) :
    ∃ b, datagram.specific_destination_valid a bk sd iface = ok b ∧
      (b = true ↔ Udp.SpecificDestinationValid ctx) ∧
      (b = true ↔ Udp.IpDelivery ctx) :=
  specific_destination_valid_core a bk sd iface ctx ha hbk hsd hif

/-! ## Full context-aware reception (`Receive`, `ReceiveRecommended`, `AcceptAllowed`,
`RejectAllowed`) -/

/-- `receive` implements the full UDP reception rules (RFC 768; RFC 1122
4.1.3.4 to 4.1.3.6; RFC 8200 8.1; RFC 6936 section 4, items 5 to 9; RFC 8085
3.4.1): it always produces a `Udp.Receive` and `Udp.ReceiveRecommended`
outcome, accepts with `Udp.AcceptAllowed` and rejects with `Udp.RejectAllowed`
only when no acceptance is allowed. -/
theorem receive_rfc (T : Type) (inst : datagram.ReceiveTunnels T) (t : T)
    (s : Slice U8) (rctx : datagram.ReceiveContext) (ctx : Udp.RecvCtx)
    (ha : same rctx.addresses ctx.addrs)
    (hsrc : (match rctx.source with | .Valid => false | .Invalid => true) = ctx.sourceInvalid)
    (hnc : (match rctx.no_checksum with | .Accept => false | .Refuse => true) = ctx.refuseNoChecksum)
    (hsd : specSd rctx.specific_destination = ctx.specificDestination)
    (hdel : Udp.SpecificDestinationValid ctx)
    (he : ∀ p : Std.U16, inst.port_enabled t p = ok (ctx.tunnelPorts.modeAt p.val).isSome)
    (hav : ∀ p : Std.U16, inst.addresses_valid t p rctx.addresses =
      ok ((ctx.tunnelPorts.modeAt p.val).any fun m => m.addressesValid ctx.addrs)) :
    ∃ o, datagram.receive inst s rctx t = ok o ∧
      Udp.Receive ctx (octs s.val) (specOut o ctx) ∧
      Udp.ReceiveRecommended ctx (octs s.val) (specOut o ctx) ∧
      match o with
      | .Accept d =>
          Udp.AcceptAllowed ctx (octs s.val) (specDel d ctx) ∧
          same d.addresses ctx.addrs
      | .Reject r =>
          Udp.RejectAllowed ctx (octs s.val) (specErr r.error) ∧
          ∀ d, ¬ Udp.AcceptAllowed ctx (octs s.val) d := by
  obtain ⟨res⟩ := receive_core T inst t s rctx ctx ha hsrc hnc hsd hdel he hav
  have htail : Udp.ReceiveRecommended ctx (octs s.val) (specOut res.outcome ctx) ∧
      match res.outcome with
      | .Accept d =>
          Udp.AcceptAllowed ctx (octs s.val) (specDel d ctx) ∧
          same d.addresses ctx.addrs
      | .Reject r =>
          Udp.RejectAllowed ctx (octs s.val) (specErr r.error) ∧
          ∀ d, ¬ Udp.AcceptAllowed ctx (octs s.val) d :=
    ⟨res.recv_rec, res.detail⟩
  exact ⟨res.outcome, res.call, res.recv, htail⟩

/-! ## Sending: routing header, checksum omission (`MayOmitChecksum`),
and recommended encoding (`EncodesRecommended`) -/

/-- `may_omit_checksum` decides `Udp.MayOmitChecksum` (RFC 768; RFC 1122
4.1.3.4; RFC 8200 8.1; RFC 6936 section 4 items 3-4, section 5 item 1). -/
theorem may_omit_checksum_rfc (T : Type) (inst : datagram.SendTunnels T) (t : T)
    (sctx : datagram.SendContext) (ctx : Udp.SendCtx) (src dst : Std.U16)
    (id : String → Std.U32)
    (ha : same sctx.addresses ctx.addrs)
    (hv4 : (match sctx.ipv4_checksum with | .On => false | .Off => true) = ctx.checksumOff)
    (hreq : (match sctx.require_checksum with | .Default => false | .Required => true) =
      ctx.requireChecksum)
    (hsend : ∀ p : Std.U16, inst.sender_protocol t p =
      ok ((ctx.tunnelPorts.modeAt p.val).map fun m => id m.assessment.protocol))
    (hrecv : ∀ p : Std.U16, inst.receiver_protocol t p =
      ok ((ctx.receiverTunnelPorts.modeAt p.val).map fun m => id m.assessment.protocol))
    (hinj : ∀ m₁ m₂,
      (ctx.tunnelPorts.modeAt src.val = some m₁ ∨ ctx.tunnelPorts.modeAt dst.val = some m₁) →
      ctx.receiverTunnelPorts.modeAt dst.val = some m₂ →
      (id m₁.assessment.protocol = id m₂.assessment.protocol ↔
        m₁.assessment.protocol = m₂.assessment.protocol)) :
    ∃ b, datagram.may_omit_checksum inst sctx t src dst = ok b ∧
      (b = true ↔ Udp.MayOmitChecksum ctx src.val dst.val) :=
  may_omit_checksum_core T inst t sctx ctx src dst id ha hv4 hreq hsend hrecv hinj

/-- `write_recommended` writes a datagram following RFC 8085 section 5.1
(nonzero source port), RFC 8200 section 8.1 (Routing header final destination),
and `Udp.MayOmitChecksum`, producing `Udp.EncodesRecommended` on success and
leaving the buffer unchanged on refusal. The call takes no IP options, so the
datagram has none with a source route still to go (`direct`). -/
theorem write_recommended_rfc (T : Type) (inst : datagram.SendTunnels T) (t : T)
    (sctx : datagram.SendContext) (route : Slice (Std.Array U8 16#usize))
    (segLeft : Usize) (req : datagram.SendRequest) (o : Slice U8)
    (ctx : Udp.SendCtx) (id : String → Std.U32)
    (ha : same sctx.addresses ctx.addrs)
    (hroute : route.val.map (fun a => octs a.val) = ctx.route.map Subtype.val)
    (hseg : segLeft.val = ctx.routeSegmentsLeft)
    (direct : ctx.checksumAddrs = Udp.routingAddrs ctx.addrs ctx.route ctx.routeSegmentsLeft)
    (hv4 : (match sctx.ipv4_checksum with | .On => false | .Off => true) = ctx.checksumOff)
    (hreq : (match sctx.require_checksum with | .Default => false | .Required => true) =
      ctx.requireChecksum)
    (hsend : ∀ p : Std.U16, inst.sender_protocol t p =
      ok ((ctx.tunnelPorts.modeAt p.val).map fun m => id m.assessment.protocol))
    (hrecv : ∀ p : Std.U16, inst.receiver_protocol t p =
      ok ((ctx.receiverTunnelPorts.modeAt p.val).map fun m => id m.assessment.protocol))
    (hinj : ∀ m₁ m₂,
      (ctx.tunnelPorts.modeAt req.source_port.val = some m₁ ∨
        ctx.tunnelPorts.modeAt req.destination_port.val = some m₁) →
      ctx.receiverTunnelPorts.modeAt req.destination_port.val = some m₂ →
      (id m₁.assessment.protocol = id m₂.assessment.protocol ↔
        m₁.assessment.protocol = m₂.assessment.protocol)) :
    ∃ w o', datagram.write_recommended inst sctx route segLeft t req o = ok (w, o') ∧
      (w = true ↔ Udp.headerLen ≤ o.length ∧
        Udp.Datagram.Fits ⟨req.source_port.val, req.destination_port.val,
          octs (o.val.drop Udp.headerLen)⟩ ∧
        req.source_port.val ≠ 0 ∧
        (req.checksum = .Omitted →
          Udp.MayOmitChecksum ctx req.source_port.val req.destination_port.val)) ∧
      (w = true →
        Udp.EncodesRecommended ctx
          ⟨req.source_port.val, req.destination_port.val, octs (o.val.drop Udp.headerLen)⟩
          (octs o'.val)) ∧
      (w = false → o' = o) := by
  obtain ⟨r⟩ := write_recommended_out T inst t sctx route segLeft req o ctx id
    ha hroute hseg direct hv4 hreq hsend hrecv hinj
  have htail : (r.wrote = true ↔ Udp.headerLen ≤ o.length ∧
        Udp.Datagram.Fits ⟨req.source_port.val, req.destination_port.val,
          octs (o.val.drop Udp.headerLen)⟩ ∧
        req.source_port.val ≠ 0 ∧
        (req.checksum = .Omitted →
          Udp.MayOmitChecksum ctx req.source_port.val req.destination_port.val)) ∧
      (r.wrote = true →
        Udp.EncodesRecommended ctx
          ⟨req.source_port.val, req.destination_port.val, octs (o.val.drop Udp.headerLen)⟩
          (octs r.out.val)) ∧
      (r.wrote = false → r.out = o) :=
    ⟨r.iff, r.encodes, r.unchanged⟩
  exact ⟨r.wrote, r.out, r.call, htail⟩

/-! ## ICMPv6 zero-checksum origin verification (`IcmpQuote.Originated`, `IcmpActAllowed`) -/

/-- `quote_originated` decides `Udp.IcmpQuote.Originated` (RFC 6936 section 4,
item 10). -/
theorem quote_originated_rfc (T : Type) (inst : datagram.LocalPorts T) (t : T)
    (q : datagram.IcmpQuote) (localAddrs : Slice addresses.Address)
    (sq : Udp.IcmpQuote) (loc : List Udp.Bytes) (sends : Nat → Prop)
    (ha : same q.addresses sq.addrs)
    (hs : q.source_port.val = sq.srcPort)
    (hloc : loc = localAddrs.val.map fun x =>
      match x with | .V4 b => octs b.val | .V6 b => octs b.val)
    (hp : ∀ p : Std.U16, ∃ b, inst.sends_from t p = ok b ∧ (b = true ↔ sends p.val)) :
    ∃ b, datagram.quote_originated inst q localAddrs t = ok b ∧
      (b = true ↔ sq.Originated loc sends) :=
  quote_originated_core T inst t q localAddrs sq loc sends ha hs hloc hp

/-- `icmp_act_allowed` implements `Udp.IcmpActAllowed` (RFC 6936 section 4,
item 10): for IPv6 packets with a zero UDP checksum, acting is allowed iff
the quoted packet originated from this node. -/
theorem icmp_act_allowed_rfc (T : Type) (inst : datagram.LocalPorts T) (t : T)
    (q : datagram.IcmpQuote) (ck : datagram.Checksum) (localAddrs : Slice addresses.Address)
    (sq : Udp.IcmpQuote) (loc : List Udp.Bytes) (sends : Nat → Prop)
    (ha : same q.addresses sq.addrs)
    (hs : q.source_port.val = sq.srcPort)
    (hloc : loc = localAddrs.val.map fun x =>
      match x with | .V4 b => octs b.val | .V6 b => octs b.val)
    (hp : ∀ p : Std.U16, ∃ b, inst.sends_from t p = ok b ∧ (b = true ↔ sends p.val)) :
    ∃ b, datagram.icmp_act_allowed inst q ck localAddrs t = ok b ∧
      Udp.IcmpActAllowed sq (match ck with | .Computed => false | .Omitted => true) loc sends b ∧
      (b = true ↔
        (sq.addrs.isV6 = true →
          (match ck with | .Computed => false | .Omitted => true) = true →
          sq.Originated loc sends)) :=
  icmp_act_allowed_core T inst t q ck localAddrs sq loc sends ha hs hloc hp

end UdpContext
