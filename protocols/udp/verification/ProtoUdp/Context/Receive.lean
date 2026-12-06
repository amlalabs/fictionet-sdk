import FictionetProtoUdp
import Library
import UdpDatagram
import ProtoUdp.Context.Search
import ProtoUdp.Effect.Receive

/-! # Full context-aware reception helpers for `UdpContext`

Proves `datagram::receive` soundness against `Udp.Receive`, `Udp.ReceiveRecommended`,
`Udp.AcceptAllowed`, and `Udp.RejectAllowed` through `ProtoUdpEffect.receive_of_run`. -/

open Aeneas Aeneas.Std Result fictionet_proto_udp

namespace UdpContext

set_option quotPrecheck false in
/-- The spec's octets for translated octets: the same bits. -/
local notation:max "octs " l:max => List.map (fun b : U8 => (⟨b.bv⟩ : UInt8)) l

set_option quotPrecheck false in
/-- Map a translated `SpecificDestination` to the spec's `Option Udp.Bytes`. -/
local notation:max "specSd " sd:max =>
  match sd with
  | datagram.SpecificDestination.None => (none : Option Udp.Bytes)
  | datagram.SpecificDestination.V4 x => some (octs x.val)
  | datagram.SpecificDestination.V6 x => some (octs x.val)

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

/-! ## Small named helpers for `Udp.AcceptAllowed` and `Udp.RejectAllowed` -/

private theorem reject_rec_of_zero {ctx : Udp.RecvCtx} {b : Udp.Bytes} {e : Udp.RecvError}
    {z : Bool} (hrej : Udp.RejectAllowed ctx b e) (hz : z = true ↔ Udp.ZeroChecksumError ctx b) :
    Udp.Receive ctx b (.reject e false z) ∧
    Udp.ReceiveRecommended ctx b (.reject e false z) := by
  have hr : Udp.Receive ctx b (.reject e false z) := by
    refine ⟨hrej, ?_⟩
    cases z
    · exact Or.inl rfl
    · exact Or.inr (hz.1 rfl)
  refine ⟨hr, hr, fun hze e' l' z' ho => ?_⟩
  cases ho
  exact ⟨hz.2 hze, fun _ => rfl⟩

private theorem and_tail {P Q : Prop} (h : P ∧ Q) : Q := h.2

private theorem unpack_prop {P : Prop} (h : P) : P := h

private theorem accept_header_and_rest {ctx : Udp.RecvCtx} {b : Udp.Bytes} {del : Udp.Delivered}
    (hacc : Udp.AcceptAllowed ctx b del) :
    ∃ h, Udp.parseHeader b = some h ∧ Udp.LengthOk b h ∧
      (ctx.sourceInvalid = false ∧
        ((h.checksum ≠ Udp.noChecksum ∧ Udp.ChecksumMatches ctx b h ∧ del.checksummed = true) ∨
         (h.checksum = Udp.noChecksum ∧ Udp.ZeroChecksumPermitted ctx h.dstPort ∧
           Udp.ZeroChecksumAddressesValid ctx h.dstPort ∧ Udp.RefusesNoChecksum ctx = false ∧
           del.checksummed = false))) := by
  obtain ⟨h, h1⟩ := hacc
  have h2 := and_tail h1
  have h3 := and_tail h2
  have h4 := and_tail h3
  have hpair : ctx.sourceInvalid = false ∧
      ((h.checksum ≠ Udp.noChecksum ∧ Udp.ChecksumMatches ctx b h ∧ del.checksummed = true) ∨
       (h.checksum = Udp.noChecksum ∧ Udp.ZeroChecksumPermitted ctx h.dstPort ∧
         Udp.ZeroChecksumAddressesValid ctx h.dstPort ∧ Udp.RefusesNoChecksum ctx = false ∧
         del.checksummed = false)) := ⟨h3.1, h4.1⟩
  exact ⟨h, h1.1, h2.1, hpair⟩

private theorem accept_src_valid {ctx : Udp.RecvCtx} {b : Udp.Bytes} {del : Udp.Delivered}
    (hacc : Udp.AcceptAllowed ctx b del) : ctx.sourceInvalid = false := by
  obtain ⟨_, -, -, hrest⟩ := accept_header_and_rest hacc
  exact (unpack_prop hrest).1

private theorem accept_header_ok {ctx : Udp.RecvCtx} {b : Udp.Bytes} {del : Udp.Delivered}
    (hacc : Udp.AcceptAllowed ctx b del) :
    ∃ h, Udp.parseHeader b = some h ∧ Udp.LengthOk b h := by
  obtain ⟨h, hp, hlo, -⟩ := accept_header_and_rest hacc
  exact ⟨h, hp, hlo⟩

private theorem accept_csum_branch {ctx : Udp.RecvCtx} {b : Udp.Bytes} {del : Udp.Delivered}
    {h : Udp.Header} (hp : Udp.parseHeader b = some h) (hacc : Udp.AcceptAllowed ctx b del) :
    (h.checksum ≠ Udp.noChecksum ∧ Udp.ChecksumMatches ctx b h ∧ del.checksummed = true) ∨
    (h.checksum = Udp.noChecksum ∧ Udp.ZeroChecksumPermitted ctx h.dstPort ∧
      Udp.ZeroChecksumAddressesValid ctx h.dstPort ∧ Udp.RefusesNoChecksum ctx = false ∧
      del.checksummed = false) := by
  obtain ⟨h', hp', -, hrest⟩ := accept_header_and_rest hacc
  rw [hp, Option.some.injEq] at hp'
  subst hp'
  exact (unpack_prop hrest).2

private theorem accept_zero_tail {ctx : Udp.RecvCtx} {b : Udp.Bytes} {del : Udp.Delivered}
    {h : Udp.Header} (hp : Udp.parseHeader b = some h) (hck0 : h.checksum = Udp.noChecksum)
    (hacc : Udp.AcceptAllowed ctx b del) :
    Udp.ZeroChecksumPermitted ctx h.dstPort ∧
      Udp.ZeroChecksumAddressesValid ctx h.dstPort ∧
      Udp.RefusesNoChecksum ctx = false := by
  rcases accept_csum_branch hp hacc with hnz | hz
  · exact absurd hck0 hnz.1
  · have hz1 := and_tail hz
    have hz2 := and_tail hz1
    have hz3 := and_tail hz2
    exact ⟨hz1.1, hz2.1, hz3.1⟩

private theorem accept_nonzero_matches {ctx : Udp.RecvCtx} {b : Udp.Bytes} {del : Udp.Delivered}
    {h : Udp.Header} (hp : Udp.parseHeader b = some h) (hck_nz : h.checksum ≠ Udp.noChecksum)
    (hacc : Udp.AcceptAllowed ctx b del) :
    Udp.ChecksumMatches ctx b h := by
  rcases accept_csum_branch hp hacc with hnz | hz
  · exact (and_tail hnz).1
  · exact absurd hz.1 hck_nz

private theorem mk_reject_zero_addrs {ctx : Udp.RecvCtx} {b : Udp.Bytes} {h : Udp.Header}
    (hp : Udp.parseHeader b = some h) (hck : h.checksum = Udp.noChecksum)
    (hperm : Udp.ZeroChecksumPermitted ctx h.dstPort)
    (hna : ¬ Udp.ZeroChecksumAddressesValid ctx h.dstPort) :
    Udp.RejectAllowed ctx b .zeroChecksumAddresses := by
  have htail : Udp.ZeroChecksumPermitted ctx h.dstPort ∧ ¬ Udp.ZeroChecksumAddressesValid ctx h.dstPort :=
    ⟨hperm, hna⟩
  exact ⟨h, hp, hck, htail⟩

private theorem mk_reject_no_csum_refused {ctx : Udp.RecvCtx} {b : Udp.Bytes} {h : Udp.Header}
    (hp : Udp.parseHeader b = some h) (hck : h.checksum = Udp.noChecksum)
    (hperm : Udp.ZeroChecksumPermitted ctx h.dstPort)
    (href : Udp.RefusesNoChecksum ctx = true) :
    Udp.RejectAllowed ctx b .noChecksumRefused := by
  have htail : Udp.ZeroChecksumPermitted ctx h.dstPort ∧ Udp.RefusesNoChecksum ctx = true :=
    ⟨hperm, href⟩
  exact ⟨h, hp, hck, htail⟩

private theorem mk_accept_zero {ctx : Udp.RecvCtx} {b : Udp.Bytes} {d : Udp.Delivered}
    {h : Udp.Header}
    (hp : Udp.parseHeader b = some h) (hlo : Udp.LengthOk b h)
    (hsrc : ctx.sourceInvalid = false)
    (hck0 : h.checksum = Udp.noChecksum)
    (hperm : Udp.ZeroChecksumPermitted ctx h.dstPort)
    (haddr : Udp.ZeroChecksumAddressesValid ctx h.dstPort)
    (href : Udp.RefusesNoChecksum ctx = false)
    (hcm : d.checksummed = false)
    (hsp : d.srcPort = Udp.replyPort h.srcPort) (hdp : d.dstPort = h.dstPort)
    (hdata : d.data = Udp.datagramData b h) (haddrs : d.addrs = ctx.addrs)
    (hsd : d.specificDestination = ctx.specificDestination)
    (hdel : Udp.SpecificDestinationValid ctx) :
    Udp.AcceptAllowed ctx b d := by
  have hztail : Udp.ZeroChecksumAddressesValid ctx h.dstPort ∧
      Udp.RefusesNoChecksum ctx = false ∧ d.checksummed = false := ⟨haddr, href, hcm⟩
  have hzero : h.checksum = Udp.noChecksum ∧ Udp.ZeroChecksumPermitted ctx h.dstPort ∧
      Udp.ZeroChecksumAddressesValid ctx h.dstPort ∧ Udp.RefusesNoChecksum ctx = false ∧
      d.checksummed = false := ⟨hck0, hperm, hztail⟩
  have hdtail : d.addrs = ctx.addrs ∧ d.specificDestination = ctx.specificDestination ∧
      Udp.SpecificDestinationValid ctx := ⟨haddrs, hsd, hdel⟩
  have hdel_eq : d.srcPort = Udp.replyPort h.srcPort ∧ d.dstPort = h.dstPort ∧
      d.data = Udp.datagramData b h ∧ d.addrs = ctx.addrs ∧
      d.specificDestination = ctx.specificDestination ∧ Udp.SpecificDestinationValid ctx :=
    ⟨hsp, hdp, hdata, hdtail⟩
  have hbody : ctx.sourceInvalid = false ∧
      ((h.checksum ≠ Udp.noChecksum ∧ Udp.ChecksumMatches ctx b h ∧ d.checksummed = true) ∨
       (h.checksum = Udp.noChecksum ∧ Udp.ZeroChecksumPermitted ctx h.dstPort ∧
         Udp.ZeroChecksumAddressesValid ctx h.dstPort ∧ Udp.RefusesNoChecksum ctx = false ∧
         d.checksummed = false)) ∧
      (d.srcPort = Udp.replyPort h.srcPort ∧ d.dstPort = h.dstPort ∧
        d.data = Udp.datagramData b h ∧ d.addrs = ctx.addrs ∧
        d.specificDestination = ctx.specificDestination ∧ Udp.SpecificDestinationValid ctx) :=
    ⟨hsrc, Or.inr hzero, hdel_eq⟩
  exact ⟨h, hp, hlo, hbody⟩

private theorem mk_accept_nonzero {ctx : Udp.RecvCtx} {b : Udp.Bytes} {d : Udp.Delivered}
    {h : Udp.Header}
    (hp : Udp.parseHeader b = some h) (hlo : Udp.LengthOk b h)
    (hsrc : ctx.sourceInvalid = false)
    (hck_nz : h.checksum ≠ Udp.noChecksum)
    (hmatch : Udp.ChecksumMatches ctx b h)
    (hcm : d.checksummed = true)
    (hsp : d.srcPort = Udp.replyPort h.srcPort) (hdp : d.dstPort = h.dstPort)
    (hdata : d.data = Udp.datagramData b h) (haddrs : d.addrs = ctx.addrs)
    (hsd : d.specificDestination = ctx.specificDestination)
    (hdel : Udp.SpecificDestinationValid ctx) :
    Udp.AcceptAllowed ctx b d := by
  have hnz : h.checksum ≠ Udp.noChecksum ∧ Udp.ChecksumMatches ctx b h ∧ d.checksummed = true :=
    ⟨hck_nz, hmatch, hcm⟩
  have hdtail : d.addrs = ctx.addrs ∧ d.specificDestination = ctx.specificDestination ∧
      Udp.SpecificDestinationValid ctx := ⟨haddrs, hsd, hdel⟩
  have hdel_eq : d.srcPort = Udp.replyPort h.srcPort ∧ d.dstPort = h.dstPort ∧
      d.data = Udp.datagramData b h ∧ d.addrs = ctx.addrs ∧
      d.specificDestination = ctx.specificDestination ∧ Udp.SpecificDestinationValid ctx :=
    ⟨hsp, hdp, hdata, hdtail⟩
  have hbody : ctx.sourceInvalid = false ∧
      ((h.checksum ≠ Udp.noChecksum ∧ Udp.ChecksumMatches ctx b h ∧ d.checksummed = true) ∨
       (h.checksum = Udp.noChecksum ∧ Udp.ZeroChecksumPermitted ctx h.dstPort ∧
         Udp.ZeroChecksumAddressesValid ctx h.dstPort ∧ Udp.RefusesNoChecksum ctx = false ∧
         d.checksummed = false)) ∧
      (d.srcPort = Udp.replyPort h.srcPort ∧ d.dstPort = h.dstPort ∧
        d.data = Udp.datagramData b h ∧ d.addrs = ctx.addrs ∧
        d.specificDestination = ctx.specificDestination ∧ Udp.SpecificDestinationValid ctx) :=
    ⟨hsrc, Or.inl hnz, hdel_eq⟩
  exact ⟨h, hp, hlo, hbody⟩

/-! ## Zero-checksum permission and address helpers -/

theorem zero_checksum_permitted_core (T : Type) (inst : datagram.ReceiveTunnels T) (t : T)
    (a : datagram.Addresses) (ctx : Udp.RecvCtx)
    (ha : match a, ctx.addrs with
      | datagram.Addresses.V4 s d, Udp.IpAddrs.v4 s' d' _ _ => octs s.val = s' ∧ octs d.val = d'
      | datagram.Addresses.V6 s d, Udp.IpAddrs.v6 s' d' _ _ => octs s.val = s' ∧ octs d.val = d'
      | _, _ => False)
    (dst : Std.U16)
    (he : ∀ p : Std.U16, inst.port_enabled t p = ok (ctx.tunnelPorts.modeAt p.val).isSome) :
    ∃ b, datagram.zero_checksum_permitted inst a dst t = ok b ∧
      (b = true ↔ Udp.ZeroChecksumPermitted ctx dst.val) := by
  unfold Udp.ZeroChecksumPermitted Udp.TunnelEnabled
  cases a <;> cases hca : ctx.addrs <;> rw [hca] at ha
  · exact ⟨true, ProtoUdpEffect.zero_checksum_permitted_of_run .v4, by simp [Udp.IpAddrs.isV6]⟩
  · cases ha
  · cases ha
  · exact ⟨(ctx.tunnelPorts.modeAt dst.val).isSome,
      ProtoUdpEffect.zero_checksum_permitted_of_run (.v6 (he dst)),
      by simp [Udp.IpAddrs.isV6]⟩

theorem zero_checksum_addresses_valid_core (T : Type) (inst : datagram.ReceiveTunnels T) (t : T)
    (a : datagram.Addresses) (ctx : Udp.RecvCtx)
    (ha : match a, ctx.addrs with
      | datagram.Addresses.V4 s d, Udp.IpAddrs.v4 s' d' _ _ => octs s.val = s' ∧ octs d.val = d'
      | datagram.Addresses.V6 s d, Udp.IpAddrs.v6 s' d' _ _ => octs s.val = s' ∧ octs d.val = d'
      | _, _ => False)
    (dst : Std.U16)
    (hav : ∀ p : Std.U16, inst.addresses_valid t p a =
      ok ((ctx.tunnelPorts.modeAt p.val).any fun m => m.addressesValid ctx.addrs)) :
    ∃ b, datagram.zero_checksum_addresses_valid inst a dst t = ok b ∧
      (b = true ↔ Udp.ZeroChecksumAddressesValid ctx dst.val) := by
  unfold Udp.ZeroChecksumAddressesValid
  cases a <;> cases hca : ctx.addrs <;> rw [hca] at ha
  · exact ⟨true, ProtoUdpEffect.zero_checksum_addresses_valid_of_run .v4, by simp [Udp.IpAddrs.isV6]⟩
  · cases ha
  · cases ha
  · exact ⟨(ctx.tunnelPorts.modeAt dst.val).any fun m => m.addressesValid ctx.addrs,
      ProtoUdpEffect.zero_checksum_addresses_valid_of_run (.v6 (hav dst)),
      by simp [hca, Udp.IpAddrs.isV6]⟩

/-! ## Full `receive` core theorem -/

/-- Spec outcome projection for `ReceiveOut` without generalizing fields. -/
def receiveSpecOut (o : datagram.ReceiveOutcome) (ctx : Udp.RecvCtx) : Udp.Outcome :=
  specOut o ctx

/-- Branch detail predicate for `ReceiveOut` without generalizing fields. -/
def receiveDetail (s : Slice U8) (ctx : Udp.RecvCtx)
    (o : datagram.ReceiveOutcome) : Prop :=
  match o with
  | .Accept d =>
      Udp.AcceptAllowed ctx (octs s.val) (specDel d ctx) ∧
      match d.addresses, ctx.addrs with
      | datagram.Addresses.V4 s d, Udp.IpAddrs.v4 s' d' _ _ => octs s.val = s' ∧ octs d.val = d'
      | datagram.Addresses.V6 s d, Udp.IpAddrs.v6 s' d' _ _ => octs s.val = s' ∧ octs d.val = d'
      | _, _ => False
  | .Reject r =>
      Udp.RejectAllowed ctx (octs s.val) (specErr r.error) ∧
      ∀ d, ¬ Udp.AcceptAllowed ctx (octs s.val) d

/-- Named result of `datagram::receive` for `UdpContext.receive_rfc`. -/
structure ReceiveOut {T : Type} (inst : datagram.ReceiveTunnels T) (t : T)
    (s : Slice U8) (rctx : datagram.ReceiveContext) (ctx : Udp.RecvCtx) where
  outcome : datagram.ReceiveOutcome
  recv : Udp.Receive ctx (octs s.val) (receiveSpecOut outcome ctx)
  recv_rec : Udp.ReceiveRecommended ctx (octs s.val) (receiveSpecOut outcome ctx)
  detail : receiveDetail s ctx outcome
  call : datagram.receive inst s rctx t = ok outcome

private theorem refuses_no_checksum_val {rctx : datagram.ReceiveContext} {ctx : Udp.RecvCtx}
    (ha : match rctx.addresses, ctx.addrs with
      | datagram.Addresses.V4 s d, Udp.IpAddrs.v4 s' d' _ _ => octs s.val = s' ∧ octs d.val = d'
      | datagram.Addresses.V6 s d, Udp.IpAddrs.v6 s' d' _ _ => octs s.val = s' ∧ octs d.val = d'
      | _, _ => False)
    (hnc : (match rctx.no_checksum with | .Accept => false | .Refuse => true) = ctx.refuseNoChecksum) :
    ProtoUdpEffect.refusesNoChecksumValue rctx = Udp.RefusesNoChecksum ctx := by
  unfold ProtoUdpEffect.refusesNoChecksumValue Udp.RefusesNoChecksum
  cases ha_c : rctx.addresses <;> rw [ha_c] at ha <;>
    cases hca : ctx.addrs <;> rw [hca] at ha
  · cases hnc_c : rctx.no_checksum <;> rw [hnc_c] at hnc <;>
      simp [Udp.IpAddrs.isV6, ← hnc]
  · cases ha
  · cases ha
  · simp [Udp.IpAddrs.isV6]

theorem receive_core (T : Type) (inst : datagram.ReceiveTunnels T) (t : T)
    (s : Slice U8) (rctx : datagram.ReceiveContext) (ctx : Udp.RecvCtx)
    (ha : match rctx.addresses, ctx.addrs with
      | datagram.Addresses.V4 s d, Udp.IpAddrs.v4 s' d' _ _ => octs s.val = s' ∧ octs d.val = d'
      | datagram.Addresses.V6 s d, Udp.IpAddrs.v6 s' d' _ _ => octs s.val = s' ∧ octs d.val = d'
      | _, _ => False)
    (hsrc : (match rctx.source with | .Valid => false | .Invalid => true) = ctx.sourceInvalid)
    (hnc : (match rctx.no_checksum with | .Accept => false | .Refuse => true) = ctx.refuseNoChecksum)
    (hsd : specSd rctx.specific_destination = ctx.specificDestination)
    (hdel : Udp.SpecificDestinationValid ctx)
    (he : ∀ p : Std.U16, inst.port_enabled t p = ok (ctx.tunnelPorts.modeAt p.val).isSome)
    (hav : ∀ p : Std.U16, inst.addresses_valid t p rctx.addresses =
      ok ((ctx.tunnelPorts.modeAt p.val).any fun m => m.addressesValid ctx.addrs)) :
    Nonempty (ReceiveOut inst t s rctx ctx) := by
  obtain ⟨zl, hzl, hzl_iff⟩ := zero_checksum_error_core T inst t s rctx.addresses ctx ha he
  have hrz := ProtoUdpEffect.is_zero_checksum_error_to_run hzl
  cases hsrc_c : rctx.source with
  | Invalid =>
    rw [hsrc_c] at hsrc
    have hcall := ProtoUdpEffect.receive_of_run (.invalid_source hrz hsrc_c)
    have hrej : Udp.RejectAllowed ctx (octs s.val) .invalidSource := hsrc.symm
    obtain ⟨hr, hrr⟩ := reject_rec_of_zero hrej hzl_iff
    exact ⟨{
      outcome := ProtoUdpEffect.rejectValue .InvalidSource zl
      call := hcall
      recv := hr
      recv_rec := hrr
      detail := ⟨hrej, fun d hacc => by
        have hsf := accept_src_valid hacc
        rw [← hsrc] at hsf; cases hsf⟩
    }⟩
  | Valid =>
    rw [hsrc_c] at hsrc
    obtain ⟨r, hread, hread_m⟩ := UdpDatagram.read_rfc s
    have hrr_read := ProtoUdpEffect.datagram_read_to_run hread
    rcases r with d | e
    · obtain ⟨hp, hlo, hoc, hdata⟩ := unpack_prop hread_m
      set ck := core.num.U16.from_be_bytes d.header.checksum
      set dp := core.num.U16.from_be_bytes d.header.destination
      set sp := core.num.U16.from_be_bytes d.header.source
      have hreply : Option.map (fun p : Std.U16 => p.val) (if sp = 0#u16 then none else some sp) =
          Udp.replyPort sp.val := by
        unfold Udp.replyPort
        by_cases hsp0 : sp = 0#u16
        · rw [hsp0]; simp
        · have hv : sp.val ≠ 0 := fun e => hsp0 (UScalar.eq_of_val_eq (by simpa using e))
          simp [hsp0, hv]
      by_cases hck0 : ck = 0#u16
      · have hck_val : ck.val = Udp.noChecksum := by rw [hck0]; rfl
        obtain ⟨bp, hbp, hbp_iff⟩ := zero_checksum_permitted_core T inst t rctx.addresses ctx ha dp he
        have hrp := ProtoUdpEffect.zero_checksum_permitted_to_run hbp
        cases bp with
        | false =>
          have hnp : ¬ Udp.ZeroChecksumPermitted ctx dp.val :=
            fun hp' => Bool.false_ne_true (hbp_iff.2 hp')
          have hcall := ProtoUdpEffect.receive_of_run
            (.read_ok hrz hsrc_c hrr_read (.zero_not_permitted hck0 hrp))
          have hrej : Udp.RejectAllowed ctx (octs s.val) .zeroChecksumIPv6 :=
            ⟨_, hp, hck_val, hnp⟩
          obtain ⟨hr, hrr⟩ := reject_rec_of_zero hrej hzl_iff
          exact ⟨{
            outcome := ProtoUdpEffect.rejectValue .ZeroChecksumIpv6 zl
            call := hcall
            recv := hr
            recv_rec := hrr
            detail := ⟨hrej, fun del hacc => hnp (accept_zero_tail hp hck_val hacc).1⟩
          }⟩
        | true =>
          have hperm : Udp.ZeroChecksumPermitted ctx dp.val := hbp_iff.1 rfl
          obtain ⟨ba, hba, hba_iff⟩ := zero_checksum_addresses_valid_core T inst t rctx.addresses ctx ha dp hav
          have hra := ProtoUdpEffect.zero_checksum_addresses_valid_to_run hba
          cases ba with
          | false =>
            have hna : ¬ Udp.ZeroChecksumAddressesValid ctx dp.val :=
              fun ha' => Bool.false_ne_true (hba_iff.2 ha')
            have hcall := ProtoUdpEffect.receive_of_run
              (.read_ok hrz hsrc_c hrr_read (.zero_bad_addrs hck0 hrp hra))
            have hrej := mk_reject_zero_addrs hp hck_val hperm hna
            obtain ⟨hr, hrr⟩ := reject_rec_of_zero hrej hzl_iff
            exact ⟨{
              outcome := ProtoUdpEffect.rejectValue .ZeroChecksumAddresses zl
              call := hcall
              recv := hr
              recv_rec := hrr
              detail := ⟨hrej, fun del hacc => hna (accept_zero_tail hp hck_val hacc).2.1⟩
            }⟩
          | true =>
            have haddr_ok : Udp.ZeroChecksumAddressesValid ctx dp.val := hba_iff.1 rfl
            have href_eq := refuses_no_checksum_val ha hnc
            cases href_c : Udp.RefusesNoChecksum ctx with
            | true =>
              have hcall := ProtoUdpEffect.receive_of_run
                (.read_ok hrz hsrc_c hrr_read (.zero_refused hck0 hrp hra (href_eq.trans href_c)))
              have hrej := mk_reject_no_csum_refused hp hck_val hperm href_c
              obtain ⟨hr, hrr⟩ := reject_rec_of_zero hrej hzl_iff
              exact ⟨{
                outcome := ProtoUdpEffect.rejectValue .NoChecksumRefused zl
                call := hcall
                recv := hr
                recv_rec := hrr
                detail := ⟨hrej, fun del hacc => by
                  have hrf := (accept_zero_tail hp hck_val hacc).2.2
                  rw [href_c] at hrf; cases hrf⟩
              }⟩
            | false =>
              have hcall := ProtoUdpEffect.receive_of_run
                (.read_ok hrz hsrc_c hrr_read (.zero_accepted hck0 hrp hra (href_eq.trans href_c)))
              have hacc : Udp.AcceptAllowed ctx (octs s.val)
                  (specDel (datagram.Received.mk (if sp = 0#u16 then none else some sp)
                    dp d.data rctx.addresses false rctx.specific_destination) ctx) :=
                mk_accept_zero hp hlo hsrc.symm hck_val hperm haddr_ok href_c rfl
                  hreply rfl hdata rfl hsd hdel
              exact ⟨{
                outcome := ProtoUdpEffect.receiveAccepted d rctx false
                call := hcall
                recv := hacc
                recv_rec := Udp.acceptRecommended hacc
                detail := ⟨hacc, ha⟩
              }⟩
      · have hck_nz : ck.val ≠ Udp.noChecksum :=
          fun h0 => hck0 (UScalar.eq_of_val_eq (by simpa [Udp.noChecksum] using h0))
        obtain ⟨r', hr', hm'⟩ := UdpDatagram.verify_rfc s rctx.addresses ctx ha
        rw [hread, Result.ok.injEq] at hr'; subst hr'
        obtain ⟨bv, hbv, hbv_iff, hbv_rej⟩ := unpack_prop hm'
        have hrv := ProtoUdpEffect.verify_to_run hbv
        cases bv with
        | true =>
          have hcall := ProtoUdpEffect.receive_of_run
            (.read_ok hrz hsrc_c hrr_read (.verify_ok hck0 hrv))
          have hcm := hbv_iff.1 rfl
          have hacc : Udp.AcceptAllowed ctx (octs s.val)
              (specDel (datagram.Received.mk (if sp = 0#u16 then none else some sp)
                dp d.data rctx.addresses true rctx.specific_destination) ctx) :=
            mk_accept_nonzero hp hlo hsrc.symm hck_nz hcm rfl
              hreply rfl hdata rfl hsd hdel
          exact ⟨{
            outcome := ProtoUdpEffect.receiveAccepted d rctx true
            call := hcall
            recv := hacc
            recv_rec := Udp.acceptRecommended hacc
            detail := ⟨hacc, ha⟩
          }⟩
        | false =>
          have hcall := ProtoUdpEffect.receive_of_run
            (.read_ok hrz hsrc_c hrr_read (.verify_fail hck0 hrv))
          have hrej : Udp.RejectAllowed ctx (octs s.val) .checksumMismatch := hbv_rej rfl hck_nz
          obtain ⟨hr, hrr⟩ := reject_rec_of_zero hrej hzl_iff
          exact ⟨{
            outcome := ProtoUdpEffect.rejectValue .ChecksumMismatch zl
            call := hcall
            recv := hr
            recv_rec := hrr
            detail := ⟨hrej, fun del hacc =>
              Bool.false_ne_true (hbv_iff.2 (accept_nonzero_matches hp hck_nz hacc))⟩
          }⟩
    · obtain ⟨hno, hrej_all⟩ := hread_m
      have hcall := ProtoUdpEffect.receive_of_run (.read_refused hrz hsrc_c hrr_read)
      have hrej : Udp.RejectAllowed ctx (octs s.val)
          (specErr (ProtoUdpEffect.receiveRefusalError e)) := by
        cases e <;> exact hrej_all ctx
      obtain ⟨hr, hrr⟩ := reject_rec_of_zero hrej hzl_iff
      exact ⟨{
        outcome := ProtoUdpEffect.rejectValue (ProtoUdpEffect.receiveRefusalError e) zl
        call := hcall
        recv := hr
        recv_rec := hrr
        detail := ⟨hrej, fun del hacc => hno (accept_header_ok hacc)⟩
      }⟩

end UdpContext
