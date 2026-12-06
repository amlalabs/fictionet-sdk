import FictionetProtoUdp
import Library
import UdpDatagram
import ProtoUdp.Context.Search
import ProtoUdp.Effect.RoutingAddresses
import ProtoUdp.Effect.MayOmitChecksum
import ProtoUdp.Effect.WriteRecommended
import ProtoUdp.Effect.QuoteOriginated
import ProtoUdp.Effect.IcmpActAllowed

/-! # Sending and ICMPv6 quote helpers for `UdpContext`

Proves `datagram::routing_addresses`, `datagram::may_omit_checksum`,
`datagram::write_recommended`, `datagram::quote_originated`, and
`datagram::icmp_act_allowed` through `ProtoUdpEffect.*`. -/

open Aeneas Aeneas.Std Result fictionet_proto_udp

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

/-! ## Routing header final destination -/

theorem routing_addresses_run_spec (a : datagram.Addresses) (addrs : Udp.IpAddrs)
    (ha : same a addrs)
    (route : Slice (Std.Array U8 16#usize)) (segLeft : Usize)
    (sroute : List Udp.Ipv6Address) (sseg : Nat)
    (hroute : route.val.map (fun x => octs x.val) = sroute.map Subtype.val)
    (hseg : segLeft.val = sseg) :
    ∃ a' w, ProtoUdpEffect.RoutingAddressesRun a route segLeft a' w ∧
      same a' (Udp.routingAddrs addrs sroute sseg) := by
  unfold Udp.routingAddrs
  by_cases h0 : segLeft = 0#usize
  · have hs0 : ¬ (0 < sseg) := by rw [← hseg, h0]; decide
    simp only [hs0, ↓reduceIte]
    exact ⟨a, 1, .zero_segments h0, ha⟩
  · have hspos : 0 < sseg := by
      have hne : segLeft.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq (by simpa using e))
      omega
    simp only [hspos, ↓reduceIte]
    have hlen_eq : route.val.length = sroute.length := by
      have := congrArg List.length hroute
      simpa using this
    by_cases hemp_len : Slice.len route = 0#usize
    · have hemp : route.length = 0 := by scalar_tac
      have his : core.slice.Slice.is_empty route = ok true := by
        simp [core.slice.Slice.is_empty]
        exact List.eq_nil_of_length_eq_zero hemp
      have hnil : sroute = [] := List.eq_nil_of_length_eq_zero (by
        show sroute.length = 0; rw [← hlen_eq]; exact hemp)
      rw [hnil]
      refine ⟨a, 1, .empty_route h0 his, ?_⟩
      simp only [List.getLast?_nil]
      cases addrs <;> exact ha
    · have hpos : 0 < route.length := by
        have hne : (Slice.len route).val ≠ 0 := fun e => hemp_len (UScalar.eq_of_val_eq (by simpa using e))
        show 0 < (Slice.len route).val; omega
      have his : core.slice.Slice.is_empty route = ok false := by
        simp [core.slice.Slice.is_empty]
        intro h
        have : route.length = 0 := by show route.val.length = 0; rw [h]; rfl
        omega
      have hrl : route.val.length = route.length := rfl
      cases a <;> cases addrs
      · exact ⟨_, 1, .v4 rfl h0 his, ha⟩
      · cases ha
      · cases ha
      · rename_i src dst s' d' hs' hd'
        obtain ⟨rfl, rfl⟩ := ha
        obtain ⟨idx, hidx_ok, hidx⟩ := Library.ok_of_spec
          (Usize.sub_spec (x := Slice.len route) (y := 1#usize) (by show 1 ≤ route.length; omega))
        have hidx_val : idx.val = route.length - 1 := by simp [hidx]
        obtain ⟨last, hlast_ok, hlast_get⟩ := slice_idx_some route idx (by omega)
        have hsne : sroute ≠ [] := fun h => by rw [h, List.length_nil, hrl] at hlen_eq; omega
        obtain ⟨dlast, hdlast⟩ : ∃ dlast, sroute.getLast? = some dlast := by
          cases hg : sroute.getLast? with
          | none => exact absurd (List.getLast?_eq_none_iff.1 hg) hsne
          | some x => exact ⟨x, rfl⟩
        rw [hdlast]
        have hgl : sroute[sroute.length - 1]'(by omega) = dlast := by
          rw [List.getLast?_eq_getElem?] at hdlast
          rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hdlast
          exact hdlast
        have hmap_idx := congrArg (fun l => l[route.length - 1]?) hroute
        have h1 : (route.val.map fun x => octs x.val)[route.length - 1]? = some (octs last.val) := by
          rw [List.getElem?_map, ← hidx_val, hlast_get]; rfl
        have h2 : (sroute.map Subtype.val)[route.length - 1]? = some dlast.val := by
          rw [List.getElem?_map, ← hrl, hlen_eq, List.getElem?_eq_getElem (by omega), hgl]; rfl
        rw [h1, h2, Option.some.injEq] at hmap_idx
        have hsame_v6 : same (datagram.Addresses.V6 src last)
            (Udp.IpAddrs.v6 (octs src.val) dlast.val hs' dlast.property) := ⟨rfl, hmap_idx⟩
        exact ⟨.V6 src last, 1, .v6 rfl h0 his ⟨hidx_ok, hlast_ok⟩, hsame_v6⟩

/-! ## Checksum omission (`MayOmitChecksum`) -/

theorem may_omit_checksum_core (T : Type) (inst : datagram.SendTunnels T) (t : T)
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
      (b = true ↔ Udp.MayOmitChecksum ctx src.val dst.val) := by
  unfold Udp.MayOmitChecksum
  cases hreq_c : sctx.require_checksum with
  | Required =>
    rw [hreq_c] at hreq
    exact ⟨false, ProtoUdpEffect.may_omit_checksum_of_run (.required hreq_c), by simp [← hreq]⟩
  | Default =>
    rw [hreq_c] at hreq
    cases ha_c : sctx.addresses <;> rw [ha_c] at ha <;>
      cases hca : ctx.addrs <;> rw [hca] at ha
    · cases hv4_c : sctx.ipv4_checksum <;> rw [hv4_c] at hv4
      · exact ⟨false, ProtoUdpEffect.may_omit_checksum_of_run (.v4_on hreq_c ha_c hv4_c),
          by simp [Udp.IpAddrs.isV6, ← hreq, ← hv4]⟩
      · exact ⟨true, ProtoUdpEffect.may_omit_checksum_of_run (.v4_off hreq_c ha_c hv4_c),
          by simp [Udp.IpAddrs.isV6, ← hreq, ← hv4]⟩
    · cases ha
    · cases ha
    · cases hrm : ctx.receiverTunnelPorts.modeAt dst.val with
      | none =>
        have hrv : inst.receiver_protocol t dst = ok none := by rw [hrecv dst, hrm]; rfl
        exact ⟨false, ProtoUdpEffect.may_omit_checksum_of_run (.v6 hreq_c ha_c (.no_recv hrv)),
          by simp [Udp.IpAddrs.isV6, ← hreq]⟩
      | some mRecv =>
        have hrv : inst.receiver_protocol t dst = ok (some (id mRecv.assessment.protocol)) := by
          rw [hrecv dst, hrm]; rfl
        cases hsm1 : ctx.tunnelPorts.modeAt src.val with
        | none =>
          have hs1 : inst.sender_protocol t src = ok none := by rw [hsend src, hsm1]; rfl
          have hs2 := hsend dst
          have hv6_run : ProtoUdpEffect.MayOmitV6Run inst t src dst
              (decide (((ctx.tunnelPorts.modeAt dst.val).map fun m => id m.assessment.protocol) =
                some (id mRecv.assessment.protocol))) :=
            .dst_checked hrv hs1 (by simp) hs2
          refine ⟨_, ProtoUdpEffect.may_omit_checksum_of_run (.v6 hreq_c ha_c hv6_run), ?_⟩
          cases hsm2 : ctx.tunnelPorts.modeAt dst.val with
          | none =>
            simp [Udp.IpAddrs.isV6, ← hreq]
          | some mSend =>
            simp only [Option.map_some, Option.some.injEq, decide_eq_true_eq, ← hreq, true_and,
              Udp.IpAddrs.isV6, Bool.true_eq_false, false_and, false_or, reduceCtorEq]
            constructor
            · intro heq
              have htail : mRecv = mRecv ∧
                  mSend.assessment.protocol = mRecv.assessment.protocol :=
                ⟨rfl, (hinj mSend mRecv (Or.inr hsm2) hrm).1 heq⟩
              exact ⟨mSend, mRecv, rfl, htail⟩
            · rintro ⟨m1, m2, h12⟩
              obtain ⟨hm1, hm2, hp⟩ := _root_.id h12
              cases hm1; cases hm2
              exact (hinj mSend mRecv (Or.inr hsm2) hrm).2 hp
        | some mSend1 =>
          have hs1 : inst.sender_protocol t src = ok (some (id mSend1.assessment.protocol)) := by
            rw [hsend src, hsm1]; rfl
          by_cases heq1 : id mSend1.assessment.protocol = id mRecv.assessment.protocol
          · have hp1 : mSend1.assessment.protocol = mRecv.assessment.protocol :=
              (hinj mSend1 mRecv (Or.inl hsm1) hrm).1 heq1
            refine ⟨true, ProtoUdpEffect.may_omit_checksum_of_run
              (.v6 hreq_c ha_c (.src_matched hrv hs1 heq1)), ?_⟩
            simp only [true_iff, ← hreq, true_and, Udp.IpAddrs.isV6, Bool.true_eq_false,
              false_and, false_or]
            have hsrc_or : some mSend1 = some mSend1 ∨ ctx.tunnelPorts.modeAt dst.val = some mSend1 :=
              Or.inl rfl
            have htail : some mRecv = some mRecv ∧
                mSend1.assessment.protocol = mRecv.assessment.protocol := ⟨rfl, hp1⟩
            exact ⟨mSend1, mRecv, hsrc_or, htail⟩
          · have hnp1 : mSend1.assessment.protocol ≠ mRecv.assessment.protocol :=
              fun hp => heq1 ((hinj mSend1 mRecv (Or.inl hsm1) hrm).2 hp)
            have hs2 := hsend dst
            have hne_opt : some (id mSend1.assessment.protocol) ≠
                some (id mRecv.assessment.protocol) := by simp [heq1]
            have hv6_run : ProtoUdpEffect.MayOmitV6Run inst t src dst
                (decide (((ctx.tunnelPorts.modeAt dst.val).map fun m => id m.assessment.protocol) =
                  some (id mRecv.assessment.protocol))) :=
              .dst_checked hrv hs1 hne_opt hs2
            refine ⟨_, ProtoUdpEffect.may_omit_checksum_of_run (.v6 hreq_c ha_c hv6_run), ?_⟩
            cases hsm2 : ctx.tunnelPorts.modeAt dst.val with
            | none =>
              simp [Udp.IpAddrs.isV6, ← hreq, hnp1]
            | some mSend2 =>
              simp only [Option.map_some, Option.some.injEq, decide_eq_true_eq, ← hreq, true_and,
                Udp.IpAddrs.isV6, Bool.true_eq_false, false_and, false_or]
              constructor
              · intro heq2
                have hdst_or : mSend1 = mSend2 ∨ mSend2 = mSend2 := Or.inr rfl
                have htail : mRecv = mRecv ∧
                    mSend2.assessment.protocol = mRecv.assessment.protocol :=
                  ⟨rfl, (hinj mSend2 mRecv (Or.inr hsm2) hrm).1 heq2⟩
                exact ⟨mSend2, mRecv, hdst_or, htail⟩
              · rintro ⟨m1, m2, h12⟩
                obtain ⟨hsrc_or_dst, hm2, hp⟩ := _root_.id h12
                cases hm2
                rcases hsrc_or_dst with rfl | rfl
                · exact absurd hp hnp1
                · exact (hinj mSend2 mRecv (Or.inr hsm2) hrm).2 hp

/-! ## Recommended writing (`EncodesRecommended`) -/

/-- Named result of `datagram::write_recommended` for `UdpContext` and `UdpTunnelCodec`. -/
structure WriteRecommendedOut {T : Type} (inst : datagram.SendTunnels T) (t : T)
    (sctx : datagram.SendContext) (route : Slice (Std.Array U8 16#usize))
    (segLeft : Usize) (req : datagram.SendRequest) (o : Slice U8) (ctx : Udp.SendCtx) where
  wrote : Bool
  out : Slice U8
  call : datagram.write_recommended inst sctx route segLeft t req o = ok (wrote, out)
  iff : wrote = true ↔ Udp.headerLen ≤ o.length ∧
    Udp.Datagram.Fits ⟨req.source_port.val, req.destination_port.val,
      octs (o.val.drop Udp.headerLen)⟩ ∧
    req.source_port.val ≠ 0 ∧
    (req.checksum = .Omitted →
      Udp.MayOmitChecksum ctx req.source_port.val req.destination_port.val)
  encodes : wrote = true →
    Udp.EncodesRecommended ctx
      ⟨req.source_port.val, req.destination_port.val, octs (o.val.drop Udp.headerLen)⟩
      (octs out.val)
  unchanged : wrote = false → out = o

theorem write_recommended_out (T : Type) (inst : datagram.SendTunnels T) (t : T)
    (sctx : datagram.SendContext) (route : Slice (Std.Array U8 16#usize))
    (segLeft : Usize) (req : datagram.SendRequest) (o : Slice U8)
    (ctx : Udp.SendCtx) (id : String → Std.U32)
    (ha : same sctx.addresses ctx.addrs)
    (hroute : route.val.map (fun a => octs a.val) = ctx.route.map Subtype.val)
    (hseg : segLeft.val = ctx.routeSegmentsLeft)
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
    Nonempty (WriteRecommendedOut inst t sctx route segLeft req o ctx) := by
  by_cases hsp0 : req.source_port = 0#u16
  · exact ⟨{
      wrote := false
      out := o
      call := ProtoUdpEffect.write_recommended_of_run (.zero_source hsp0)
      iff := by simp [hsp0]
      encodes := fun h => by cases h
      unchanged := fun _ => rfl
    }⟩
  · have hsp_nz : req.source_port.val ≠ 0 :=
      fun e => hsp0 (UScalar.eq_of_val_eq (by simpa using e))
    obtain ⟨ca, _, hca_run, hca_same⟩ :=
      routing_addresses_run_spec sctx.addresses ctx.addrs ha route segLeft ctx.route
        ctx.routeSegmentsLeft hroute hseg
    cases hck : req.checksum with
    | Computed =>
      obtain ⟨wr⟩ := UdpDatagram.write_out ca ctx hca_same req.source_port req.destination_port
        .Computed (fun h => by cases h) o
      have hrw0 := ProtoUdpEffect.write_to_run wr.call
      have hrw : ProtoUdpEffect.WriteRun ca req.source_port req.destination_port
          req.checksum o (wr.wrote, wr.out)
          (ProtoUdpEffect.writeSteps ca req.source_port req.destination_port req.checksum o) := by
        rw [hck]; exact hrw0
      exact ⟨{
        wrote := wr.wrote
        out := wr.out
        call := ProtoUdpEffect.write_recommended_of_run
          (.computed hsp0 hck (.mk hca_run hrw))
        iff := by rw [wr.iff]; simp [hsp_nz, hck]
        encodes := fun ht => ⟨wr.encodes ht, hsp_nz⟩
        unchanged := wr.unchanged
      }⟩
    | Omitted =>
      obtain ⟨bm, hbm, hbm_iff⟩ :=
        may_omit_checksum_core T inst t sctx ctx req.source_port req.destination_port id
          ha hv4 hreq hsend hrecv hinj
      have hrm := ProtoUdpEffect.may_omit_checksum_to_run hbm
      cases bm with
      | false =>
        have hnom : ¬ Udp.MayOmitChecksum ctx req.source_port.val req.destination_port.val :=
          fun h => Bool.false_ne_true (hbm_iff.2 h)
        exact ⟨{
          wrote := false
          out := o
          call := ProtoUdpEffect.write_recommended_of_run (.omitted_forbidden hsp0 hck hrm)
          iff := by simp [hnom, hck]
          encodes := fun h => by cases h
          unchanged := fun _ => rfl
        }⟩
      | true =>
        have hom : Udp.MayOmitChecksum ctx req.source_port.val req.destination_port.val :=
          hbm_iff.1 rfl
        obtain ⟨wr⟩ := UdpDatagram.write_out ca ctx hca_same req.source_port req.destination_port
          .Omitted (fun _ => hom) o
        have hrw0 := ProtoUdpEffect.write_to_run wr.call
        have hrw : ProtoUdpEffect.WriteRun ca req.source_port req.destination_port
            req.checksum o (wr.wrote, wr.out)
            (ProtoUdpEffect.writeSteps ca req.source_port req.destination_port req.checksum o) := by
          rw [hck]; exact hrw0
        exact ⟨{
          wrote := wr.wrote
          out := wr.out
          call := ProtoUdpEffect.write_recommended_of_run
            (.omitted_allowed hsp0 hck hrm (.mk hca_run hrw))
          iff := by rw [wr.iff]; simp [hsp_nz, hom, hck]
          encodes := fun ht => ⟨wr.encodes ht, hsp_nz⟩
          unchanged := wr.unchanged
        }⟩

/-! ## ICMPv6 zero-checksum origin verification (`IcmpQuote.Originated`, `IcmpActAllowed`) -/

theorem quote_originated_core (T : Type) (inst : datagram.LocalPorts T) (t : T)
    (q : datagram.IcmpQuote) (localAddrs : Slice datagram.IpAddress)
    (sq : Udp.IcmpQuote) (loc : List Udp.Bytes) (sends : Nat → Prop)
    (ha : same q.addresses sq.addrs)
    (hs : q.source_port.val = sq.srcPort)
    (hloc : loc = localAddrs.val.map fun x =>
      match x with | .V4 b => octs b.val | .V6 b => octs b.val)
    (hp : ∀ p : Std.U16, ∃ b, inst.sends_from t p = ok b ∧ (b = true ↔ sends p.val)) :
    ∃ b, datagram.quote_originated inst q localAddrs t = ok b ∧
      (b = true ↔ sq.Originated loc sends) := by
  have hown : ∃ owned wo, ProtoUdpEffect.QuoteOwnedRun localAddrs q.addresses owned wo ∧
      (owned = true ↔ sq.addrs.src ∈ loc) := by
    cases ha_c : q.addresses <;> rw [ha_c] at ha <;>
      cases hsq : sq.addrs <;> rw [hsq] at ha
    · obtain ⟨rfl, -⟩ := ha
      obtain ⟨b, wc, hrun, hiff⟩ := contains_v4_run_spec localAddrs _
      exact ⟨b, wc, .v4 hrun, by rw [hiff, hloc]; rfl⟩
    · cases ha
    · cases ha
    · obtain ⟨rfl, -⟩ := ha
      obtain ⟨b, wc, hrun, hiff⟩ := contains_v6_run_spec localAddrs _
      exact ⟨b, wc, .v6 hrun, by rw [hiff, hloc]; rfl⟩
  unfold Udp.IcmpQuote.Originated
  obtain ⟨owned, _, howned_run, howned_iff⟩ := hown
  cases owned with
  | false =>
    refine ⟨false, ProtoUdpEffect.quote_originated_of_run (.not_owned howned_run), ?_⟩
    simp only [Bool.false_eq_true, false_iff, not_and]
    intro hmem _
    exact Bool.false_ne_true (howned_iff.2 hmem)
  | true =>
    obtain ⟨bp, hbp, hbp_iff⟩ := hp q.source_port
    refine ⟨bp, ProtoUdpEffect.quote_originated_of_run (.owned howned_run hbp), ?_⟩
    rw [hbp_iff, hs]
    have hmem : sq.addrs.src ∈ loc := howned_iff.1 rfl
    simp [hmem]

theorem icmp_act_allowed_core (T : Type) (inst : datagram.LocalPorts T) (t : T)
    (q : datagram.IcmpQuote) (ck : datagram.Checksum) (localAddrs : Slice datagram.IpAddress)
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
          sq.Originated loc sends)) := by
  unfold Udp.IcmpActAllowed
  cases ha_c : q.addresses <;> rw [ha_c] at ha <;>
    cases hsq : sq.addrs <;> rw [hsq] at ha
  · refine ⟨true, ProtoUdpEffect.icmp_act_allowed_of_run (.v4 ha_c),
      (fun hv6 => by simp [Udp.IpAddrs.isV6] at hv6), ?_⟩
    simp [Udp.IpAddrs.isV6]
  · cases ha
  · cases ha
  · cases ck with
    | Computed =>
      exact ⟨true, ProtoUdpEffect.icmp_act_allowed_of_run (.v6_computed ha_c rfl),
        (fun _ hzc => by cases hzc), by simp⟩
    | Omitted =>
      have ha' : same q.addresses sq.addrs := by rw [ha_c, hsq]; exact ha
      obtain ⟨b, hb, hiff⟩ := quote_originated_core T inst t q localAddrs sq loc sends ha' hs hloc hp
      have hrq := ProtoUdpEffect.quote_originated_to_run hb
      refine ⟨b, ProtoUdpEffect.icmp_act_allowed_of_run (.v6_omitted ha_c rfl hrq),
        (fun _ _ hbt => hiff.1 hbt), ?_⟩
      simp [Udp.IpAddrs.isV6, hiff]

end UdpContext
