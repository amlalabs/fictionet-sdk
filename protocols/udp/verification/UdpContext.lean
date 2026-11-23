import FictionetProtoUdp
import UdpDatagram

/-! # Context-aware UDP datagram rules against RFC 768, 1122, 2131, 6936, 8085 and 8200

The context-aware codec functions of `protocols/udp/src/datagram.rs`, each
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

/-! ## Basic byte and array helpers -/

private theorem oct_inj {a b : U8} (h : (⟨a.bv⟩ : UInt8) = ⟨b.bv⟩) : a = b := by
  cases a; cases b
  cases h
  rfl

private theorem octs_inj : ∀ {l1 l2 : List U8}, octs l1 = octs l2 → l1 = l2
  | [], [], _ => rfl
  | _ :: _, [], h => by simp at h
  | [], _ :: _, h => by simp at h
  | a :: t1, b :: t2, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [oct_inj h.1, octs_inj h.2]

private theorem octs_eq_iff (l1 l2 : List U8) : octs l1 = octs l2 ↔ l1 = l2 :=
  ⟨octs_inj, fun h => by rw [h]⟩

private theorem same_isV6 {a : datagram.Addresses} {addrs : Udp.IpAddrs} (ha : same a addrs) :
    (match a with | .V4 _ _ => false | .V6 _ _ => true) = addrs.isV6 := by
  cases a <;> cases addrs <;> simp_all [Udp.IpAddrs.isV6]

private theorem be16_oct (x y : U8) :
    Udp.be16 ⟨x.bv⟩ ⟨y.bv⟩ = x.val * 256 + y.val := by
  show Wire.beNat (Udp.toWire (octs [x, y])) = _
  rw [UdpDatagram.toWire_octs]
  simp [Wire.beNat]

private theorem u16_from_be_eq (x y : U8) :
    (core.num.U16.from_be_bytes (Std.Array.make 2#usize [x, y])).val =
      Udp.be16 ⟨x.bv⟩ ⟨y.bv⟩ := by
  rw [Pz.be16_val, be16_oct]

private theorem eq_v4_spec (a b : Std.Array U8 4#usize) :
    datagram.eq_v4 a b ⦃ r => r = true ↔ octs a.val = octs b.val ⦄ := by
  unfold datagram.eq_v4
  simp only [lift, bind_ok, WP.spec_ok, decide_eq_true_iff, octs_eq_iff]
  constructor
  · intro heq
    have hv : (core.num.U32.from_be_bytes a).val = (core.num.U32.from_be_bytes b).val := by
      rw [heq]
    rw [CodecMeaning.u32_from_be_bytes, CodecMeaning.u32_from_be_bytes] at hv
    have ha := Wire.beBytes_beNat a.val
    have hb := Wire.beBytes_beNat b.val
    have hla : a.val.length = 4 := by simp
    have hlb : b.val.length = 4 := by simp
    rw [hla] at ha; rw [hlb] at hb
    rw [← ha, ← hb, hv]
  · intro h
    have hab : a = b := Std.Array.ext _ _ h
    rw [hab]

private theorem eq_v6_loop_spec (a b : Std.Array U8 16#usize) :
    ∀ (n : Nat) (i : Usize), i.val + n = 16 →
      datagram.eq_v6_loop a b i ⦃ r =>
        r = true ↔ ∀ j, i.val ≤ j → j < 16 → a.val[j]? = b.val[j]? ⦄
  | 0, i, h => by
    rw [datagram.eq_v6_loop]
    have hge : ¬ (i < 16#usize) := by scalar_tac
    simp only [hge, ↓reduceIte, WP.spec_ok, true_iff]
    intro j hj1 hj2; omega
  | n + 1, i, h => by
    rw [datagram.eq_v6_loop]
    have hlt : i < 16#usize := by scalar_tac
    simp only [hlt, ↓reduceIte]
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    cases hne : (x != y) with
    | true =>
      simp only [↓reduceIte, WP.spec_ok, Bool.false_eq_true, false_iff, not_forall]
      refine ⟨i.val, Nat.le_refl _, by omega, ?_⟩
      have hne' : x ≠ y := by simpa [bne_iff_ne] using hne
      have hla : i.val < a.val.length := by simp; omega
      have hlb : i.val < b.val.length := by simp; omega
      rw [List.getElem?_eq_getElem hla, List.getElem?_eq_getElem hlb, ← hx, ← hy]
      intro hxy; exact hne' (Option.some.inj hxy)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have heq : x = y := by simpa [bne_iff_ne] using hne
      step as ⟨i1, hi1⟩
      refine WP.spec_mono (eq_v6_loop_spec a b n i1 (by omega)) ?_
      intro r hr
      rw [hr]
      constructor
      · intro hall j hj1 hj2
        by_cases hji : j = i.val
        · subst hji
          have hla : i.val < a.val.length := by simp; omega
          have hlb : i.val < b.val.length := by simp; omega
          rw [List.getElem?_eq_getElem hla, List.getElem?_eq_getElem hlb, ← hx, ← hy, heq]
        · exact hall j (by omega) hj2
      · intro hall j hj1 hj2
        exact hall j (by omega) hj2

private theorem eq_v6_spec (a b : Std.Array U8 16#usize) :
    datagram.eq_v6 a b ⦃ r => r = true ↔ octs a.val = octs b.val ⦄ := by
  unfold datagram.eq_v6
  refine WP.spec_mono (eq_v6_loop_spec a b 16 0#usize rfl) ?_
  intro r hr
  rw [hr, octs_eq_iff]
  constructor
  · intro hall
    apply List.ext_getElem?
    intro j
    by_cases hj : j < 16
    · exact hall j (Nat.zero_le _) hj
    · have hla : a.val.length ≤ j := by simp; omega
      have hlb : b.val.length ≤ j := by simp; omega
      rw [List.getElem?_eq_none hla, List.getElem?_eq_none hlb]
  · intro heq j _ _
    rw [heq]

/-! ## Tunnel port range lookup (`Udp.TunnelEnabled`) -/

private theorem tunnel_enabled_loop_spec (entries : Slice datagram.TunnelRange) (port : Std.U16) :
    ∀ (n : Nat) (i : Usize), i.val + n = entries.length →
      datagram.tunnel_enabled_loop entries port i ⦃ b =>
        b = true ↔ ∃ j, i.val ≤ j ∧ j < entries.length ∧
          ∃ r, entries.val[j]? = some r ∧ r.low.val ≤ port.val ∧ port.val ≤ r.high.val ⦄
  | 0, i, h => by
    rw [datagram.tunnel_enabled_loop]
    have hge : ¬ (i < Slice.len entries) := by scalar_tac
    simp only [hge, ↓reduceIte, WP.spec_ok, Bool.false_eq_true, false_iff]
    rintro ⟨j, hj1, hj2, -⟩; omega
  | n + 1, i, h => by
    rw [datagram.tunnel_enabled_loop]
    have hlt : i < Slice.len entries := by scalar_tac
    have hlen : entries.val.length = entries.length := rfl
    simp only [hlt, ↓reduceIte]
    step as ⟨entry, hentry⟩
    cases hcond : ((entry.low <= port) && (port <= entry.high)) with
    | true =>
      simp only [↓reduceIte, WP.spec_ok, true_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      refine ⟨i.val, Nat.le_refl _, by omega, entry, ?_, ?_, ?_⟩
      · rw [List.getElem?_eq_getElem (by omega), ← hentry]
      · exact hcond.1
      · exact hcond.2
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hnot : ¬ (entry.low.val ≤ port.val ∧ port.val ≤ entry.high.val) := by
        intro hc
        have : ((entry.low <= port) && (port <= entry.high)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨hc.1, hc.2⟩
        rw [hcond] at this; cases this
      step as ⟨i1, hi1⟩
      refine WP.spec_mono (tunnel_enabled_loop_spec entries port n i1 (by omega)) ?_
      intro b hb
      rw [hb]
      constructor
      · rintro ⟨j, hj1, hj2, r, hr, hlo, hhi⟩
        exact ⟨j, by omega, hj2, r, hr, hlo, hhi⟩
      · rintro ⟨j, hj1, hj2, r, hr, hlo, hhi⟩
        by_cases hji : j = i.val
        · subst hji
          rw [List.getElem?_eq_getElem (by omega), ← hentry, Option.some.injEq] at hr
          subst hr
          exact absurd ⟨hlo, hhi⟩ hnot
        · exact ⟨j, by omega, hj2, r, hr, hlo, hhi⟩

private theorem forall2_exists_idx {α β : Type} {R : α → β → Prop} {l1 : List α} {l2 : List β}
    (h : List.Forall₂ R l1 l2) {P : α → Prop} {Q : β → Prop}
    (hiff : ∀ a b, R a b → (P a ↔ Q b)) :
    (∃ j, j < l1.length ∧ ∃ a, l1[j]? = some a ∧ P a) ↔ (∃ b ∈ l2, Q b) := by
  induction h with
  | nil => simp
  | @cons a b l1' l2' hab hrest ih =>
    constructor
    · rintro ⟨j, hj, a', ha', hpa⟩
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at ha'
        subst ha'
        exact ⟨b, List.mem_cons_self, (hiff a b hab).1 hpa⟩
      | succ k =>
        simp only [List.length_cons] at hj
        simp only [List.getElem?_cons_succ] at ha'
        obtain ⟨b', hb', hqb⟩ := ih.1 ⟨k, by omega, a', ha', hpa⟩
        exact ⟨b', List.mem_cons_of_mem _ hb', hqb⟩
    · rintro ⟨b', hb', hqb⟩
      rcases List.mem_cons.1 hb' with rfl | hmem
      · exact ⟨0, by simp, a, rfl, (hiff a b' hab).2 hqb⟩
      · obtain ⟨k, hk, a', ha', hpa⟩ := ih.2 ⟨b', hmem, hqb⟩
        exact ⟨k + 1, by simp; omega, a', by simpa using ha', hpa⟩

/-- `tunnel_enabled` decides `Udp.TunnelEnabled` (RFC 8200 8.1; RFC 6936
section 4, items 3 and 6): a port is enabled iff it falls within one of the
configured tunnel port ranges. -/
theorem tunnel_enabled_rfc (entries : Slice datagram.TunnelRange)
    (ports : Udp.TunnelPorts) (port : Std.U16)
    (hr : List.Forall₂ (fun r e => r.low.val = e.low ∧ r.high.val = e.high)
      entries.val ports.entries) :
    ∃ b, datagram.tunnel_enabled entries port = ok b ∧
      (b = true ↔ Udp.TunnelEnabled ports port.val) := by
  obtain ⟨b, hb, hspec⟩ := UdpDatagram.ok_of_spec
    (tunnel_enabled_loop_spec entries port entries.length 0#usize (by simp))
  refine ⟨b, hb, ?_⟩
  rw [hspec]
  have h1 : (∃ j, (0#usize : Usize).val ≤ j ∧ j < entries.length ∧
      ∃ r, entries.val[j]? = some r ∧ r.low.val ≤ port.val ∧ port.val ≤ r.high.val) ↔
      (∃ j, j < entries.val.length ∧
        ∃ r, entries.val[j]? = some r ∧ r.low.val ≤ port.val ∧ port.val ≤ r.high.val) := by
    constructor
    · rintro ⟨j, -, hj, rest⟩; exact ⟨j, hj, rest⟩
    · rintro ⟨j, hj, rest⟩; exact ⟨j, by simp, hj, rest⟩
  rw [h1, forall2_exists_idx hr (Q := fun e => e.low ≤ port.val ∧ port.val ≤ e.high)
    (fun r e ⟨h1, h2⟩ => by rw [h1, h2])]
  simp only [Udp.TunnelEnabled, Udp.TunnelPorts.modeAt, Option.isSome_map, List.find?_isSome,
    decide_eq_true_eq]

/-! ## Zero-checksum predicates (`ZeroChecksumPermitted`, `ZeroChecksumAddressesValid`,
`ZeroChecksumError`) -/

/-- `zero_checksum_permitted` decides `Udp.ZeroChecksumPermitted` (RFC 768;
RFC 8200 8.1; RFC 6936 section 4, items 5 and 6). -/
theorem zero_checksum_permitted_rfc (T : Type) (inst : datagram.ReceiveTunnels T) (t : T)
    (a : datagram.Addresses) (ctx : Udp.RecvCtx) (ha : same a ctx.addrs) (dst : Std.U16)
    (he : ∀ p : Std.U16, inst.port_enabled t p = ok (ctx.tunnelPorts.modeAt p.val).isSome) :
    ∃ b, datagram.zero_checksum_permitted inst a dst t = ok b ∧
      (b = true ↔ Udp.ZeroChecksumPermitted ctx dst.val) := by
  unfold datagram.zero_checksum_permitted Udp.ZeroChecksumPermitted Udp.TunnelEnabled
  cases a <;> cases hca : ctx.addrs <;> rw [hca] at ha
  · exact ⟨true, rfl, by simp [Udp.IpAddrs.isV6]⟩
  · cases ha
  · cases ha
  · rw [he dst]
    exact ⟨_, rfl, by simp [Udp.IpAddrs.isV6]⟩

/-- `zero_checksum_addresses_valid` decides `Udp.ZeroChecksumAddressesValid`
(RFC 8085 3.4.1). -/
theorem zero_checksum_addresses_valid_rfc (T : Type) (inst : datagram.ReceiveTunnels T) (t : T)
    (a : datagram.Addresses) (ctx : Udp.RecvCtx) (ha : same a ctx.addrs) (dst : Std.U16)
    (hav : ∀ p : Std.U16, inst.addresses_valid t p a =
      ok ((ctx.tunnelPorts.modeAt p.val).any fun m => m.addressesValid ctx.addrs)) :
    ∃ b, datagram.zero_checksum_addresses_valid inst a dst t = ok b ∧
      (b = true ↔ Udp.ZeroChecksumAddressesValid ctx dst.val) := by
  unfold datagram.zero_checksum_addresses_valid Udp.ZeroChecksumAddressesValid
  cases a <;> cases hca : ctx.addrs <;> rw [hca] at ha
  · exact ⟨true, rfl, by simp [Udp.IpAddrs.isV6]⟩
  · cases ha
  · cases ha
  · rw [hav dst]
    exact ⟨_, rfl, by simp [hca, Udp.IpAddrs.isV6]⟩

private theorem parseHeader_of_len_lt {b : Udp.Bytes} (h : b.length < 8) :
    Udp.parseHeader b = none := by
  match b, h with
  | [], _ | [_], _ | [_, _], _ | [_, _, _], _ | [_, _, _, _], _
  | [_, _, _, _, _], _ | [_, _, _, _, _, _], _ | [_, _, _, _, _, _, _], _ => rfl

/-- `is_zero_checksum_error` decides `Udp.ZeroChecksumError` (RFC 8200 8.1;
RFC 6936 section 4, item 8). -/
theorem zero_checksum_error_rfc (T : Type) (inst : datagram.ReceiveTunnels T) (t : T)
    (s : Slice U8) (a : datagram.Addresses) (ctx : Udp.RecvCtx) (ha : same a ctx.addrs)
    (he : ∀ p : Std.U16, inst.port_enabled t p = ok (ctx.tunnelPorts.modeAt p.val).isSome) :
    ∃ b, datagram.is_zero_checksum_error inst s a t = ok b ∧
      (b = true ↔ Udp.ZeroChecksumError ctx (octs s.val)) := by
  unfold datagram.is_zero_checksum_error Udp.ZeroChecksumError Udp.TunnelEnabled
  cases a <;> cases hca : ctx.addrs <;> rw [hca] at ha
  · refine ⟨false, by simp, ?_⟩
    simp [Udp.IpAddrs.isV6]
  · cases ha
  · cases ha
  · rename_i _ _ s' d' hs' hd'
    simp only [bind_ok, ↓reduceIte]
    by_cases hlt : Slice.len s < udp.HEADER_LEN
    · simp only [hlt, ↓reduceIte]
      have hs8 : (octs s.val).length < 8 := by
        simp only [udp.HEADER_LEN] at hlt
        rw [List.length_map]; show s.length < 8; scalar_tac
      refine ⟨false, rfl, ?_⟩
      simp [parseHeader_of_len_lt hs8]
    · simp only [hlt, ↓reduceIte]
      have h8 : 8 ≤ s.val.length := by
        simp only [udp.HEADER_LEN] at hlt
        show 8 ≤ s.length; scalar_tac
      obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, rest, hl⟩ :
          ∃ b0 b1 b2 b3 b4 b5 b6 b7 rest,
            s.val = b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest := by
        match s.val, h8 with
        | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest, _ =>
          exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, rest, rfl⟩
      have hp : Udp.parseHeader (octs s.val) =
          some ⟨Udp.be16 ⟨b0.bv⟩ ⟨b1.bv⟩, Udp.be16 ⟨b2.bv⟩ ⟨b3.bv⟩,
                Udp.be16 ⟨b4.bv⟩ ⟨b5.bv⟩, Udp.be16 ⟨b6.bv⟩ ⟨b7.bv⟩⟩ := by
        rw [hl]; rfl
      refine UdpDatagram.ok_of_spec (P := fun b =>
          b = true ↔ ∃ h, Udp.parseHeader (octs s.val) = some h ∧ h.checksum = Udp.noChecksum ∧
            (Udp.IpAddrs.v6 s' d' hs' hd').isV6 = true ∧ ¬ (ctx.tunnelPorts.modeAt h.dstPort).isSome = true) ?_
      step as ⟨x6, hx6⟩
      step as ⟨x7, hx7⟩
      simp only [hl, List.getElem_cons_zero, List.getElem_cons_succ] at hx6 hx7
      subst x6 x7
      simp only [lift, bind_ok]
      split
      · rename_i hck
        simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
        rintro ⟨h, hph, hcz, -, -⟩
        rw [hp, Option.some.injEq] at hph; subst hph
        have hnz : core.num.U16.from_be_bytes (Array.make 2#usize [b6, b7]) ≠ 0#u16 := by
          simpa [bne_iff_ne] using hck
        apply hnz
        apply UScalar.eq_of_val_eq
        rw [u16_from_be_eq]; exact hcz
      · rename_i hck
        have hck0 : Udp.be16 ⟨b6.bv⟩ ⟨b7.bv⟩ = 0 := by
          rw [← u16_from_be_eq]
          simpa [bne_iff_ne] using hck
        step as ⟨x2, hx2⟩
        step as ⟨x3, hx3⟩
        simp only [hl, List.getElem_cons_zero, List.getElem_cons_succ] at hx2 hx3
        subst x2 x3
        rw [he, bind_ok, WP.spec_ok, u16_from_be_eq]
        simp only [hp, Option.some.injEq, Udp.noChecksum, Udp.IpAddrs.isV6, exists_eq_left',
          hck0, true_and, decide_eq_true_eq]

/-! ## Specific-destination delivery (`Udp.SpecificDestinationValid`, `Udp.IpDelivery`) -/

private theorem contains_v4_loop_spec (addrs : Slice datagram.IpAddress) (target : Std.Array U8 4#usize) :
    ∀ (n : Nat) (i : Usize), i.val + n = addrs.length →
      datagram.contains_v4_loop addrs target i ⦃ b =>
        b = true ↔ ∃ j, i.val ≤ j ∧ j < addrs.length ∧
          ∃ a, addrs.val[j]? = some (.V4 a) ∧ octs a.val = octs target.val ⦄
  | 0, i, h => by
    rw [datagram.contains_v4_loop]
    have hge : ¬ (i < Slice.len addrs) := by scalar_tac
    simp only [hge, ↓reduceIte, WP.spec_ok, Bool.false_eq_true, false_iff]
    rintro ⟨j, hj1, hj2, -⟩; omega
  | n + 1, i, h => by
    rw [datagram.contains_v4_loop]
    have hlt : i < Slice.len addrs := by scalar_tac
    have hlen : addrs.val.length = addrs.length := rfl
    simp only [hlt, ↓reduceIte]
    step as ⟨ia, hia⟩
    have his : datagram.is_v4_eq ia target ⦃ r =>
        r = true ↔ ∃ a, ia = .V4 a ∧ octs a.val = octs target.val ⦄ := by
      unfold datagram.is_v4_eq
      cases ia with
      | V4 a =>
        refine WP.spec_mono (eq_v4_spec a target) ?_
        intro r hr; rw [hr]; simp
      | V6 _ => simp [WP.spec_ok]
    step with his as ⟨hit, hhit⟩
    cases hit with
    | true =>
      simp only [↓reduceIte, WP.spec_ok, true_iff]
      obtain ⟨a, rfl, haeq⟩ := hhit.1 rfl
      refine ⟨i.val, Nat.le_refl _, by omega, a, ?_, haeq⟩
      rw [List.getElem?_eq_getElem (by omega), ← hia]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hnot : ¬ (∃ a, ia = .V4 a ∧ octs a.val = octs target.val) := fun hx => Bool.false_ne_true (hhit.2 hx)
      step as ⟨i1, hi1⟩
      refine WP.spec_mono (contains_v4_loop_spec addrs target n i1 (by omega)) ?_
      intro b hb
      rw [hb]
      constructor
      · rintro ⟨j, hj1, hj2, a, ha, heq⟩
        exact ⟨j, by omega, hj2, a, ha, heq⟩
      · rintro ⟨j, hj1, hj2, a, ha, heq⟩
        by_cases hji : j = i.val
        · subst hji
          rw [List.getElem?_eq_getElem (by omega), ← hia, Option.some.injEq] at ha
          exact absurd ⟨a, ha, heq⟩ hnot
        · exact ⟨j, by omega, hj2, a, ha, heq⟩

private theorem contains_v4_spec (addrs : Slice datagram.IpAddress) (target : Std.Array U8 4#usize) :
    datagram.contains_v4 addrs target ⦃ b =>
      b = true ↔ octs target.val ∈
        addrs.val.map (fun x => match x with | .V4 a => octs a.val | .V6 a => octs a.val) ⦄ := by
  unfold datagram.contains_v4
  refine WP.spec_mono (contains_v4_loop_spec addrs target addrs.length 0#usize (by simp)) ?_
  intro b hb
  rw [hb, List.mem_map]
  constructor
  · rintro ⟨j, -, hj, a, ha, heq⟩
    exact ⟨.V4 a, List.mem_of_getElem? ha, heq⟩
  · rintro ⟨x, hx, heq⟩
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hx
    cases x with
    | V4 a =>
      exact ⟨j, Nat.zero_le _, hj, a, by rw [List.getElem?_eq_getElem hj, hget], heq⟩
    | V6 a =>
      have hl := congrArg List.length heq
      simp at hl

private theorem contains_v6_loop_spec (addrs : Slice datagram.IpAddress) (target : Std.Array U8 16#usize) :
    ∀ (n : Nat) (i : Usize), i.val + n = addrs.length →
      datagram.contains_v6_loop addrs target i ⦃ b =>
        b = true ↔ ∃ j, i.val ≤ j ∧ j < addrs.length ∧
          ∃ a, addrs.val[j]? = some (.V6 a) ∧ octs a.val = octs target.val ⦄
  | 0, i, h => by
    rw [datagram.contains_v6_loop]
    have hge : ¬ (i < Slice.len addrs) := by scalar_tac
    simp only [hge, ↓reduceIte, WP.spec_ok, Bool.false_eq_true, false_iff]
    rintro ⟨j, hj1, hj2, -⟩; omega
  | n + 1, i, h => by
    rw [datagram.contains_v6_loop]
    have hlt : i < Slice.len addrs := by scalar_tac
    have hlen : addrs.val.length = addrs.length := rfl
    simp only [hlt, ↓reduceIte]
    step as ⟨ia, hia⟩
    have his : datagram.is_v6_eq ia target ⦃ r =>
        r = true ↔ ∃ a, ia = .V6 a ∧ octs a.val = octs target.val ⦄ := by
      unfold datagram.is_v6_eq
      cases ia with
      | V4 _ => simp [WP.spec_ok]
      | V6 a =>
        refine WP.spec_mono (eq_v6_spec a target) ?_
        intro r hr; rw [hr]; simp
    step with his as ⟨hit, hhit⟩
    cases hit with
    | true =>
      simp only [↓reduceIte, WP.spec_ok, true_iff]
      obtain ⟨a, rfl, haeq⟩ := hhit.1 rfl
      refine ⟨i.val, Nat.le_refl _, by omega, a, ?_, haeq⟩
      rw [List.getElem?_eq_getElem (by omega), ← hia]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hnot : ¬ (∃ a, ia = .V6 a ∧ octs a.val = octs target.val) := fun hx => Bool.false_ne_true (hhit.2 hx)
      step as ⟨i1, hi1⟩
      refine WP.spec_mono (contains_v6_loop_spec addrs target n i1 (by omega)) ?_
      intro b hb
      rw [hb]
      constructor
      · rintro ⟨j, hj1, hj2, a, ha, heq⟩
        exact ⟨j, by omega, hj2, a, ha, heq⟩
      · rintro ⟨j, hj1, hj2, a, ha, heq⟩
        by_cases hji : j = i.val
        · subst hji
          rw [List.getElem?_eq_getElem (by omega), ← hia, Option.some.injEq] at ha
          exact absurd ⟨a, ha, heq⟩ hnot
        · exact ⟨j, by omega, hj2, a, ha, heq⟩

private theorem contains_v6_spec (addrs : Slice datagram.IpAddress) (target : Std.Array U8 16#usize) :
    datagram.contains_v6 addrs target ⦃ b =>
      b = true ↔ octs target.val ∈
        addrs.val.map (fun x => match x with | .V4 a => octs a.val | .V6 a => octs a.val) ⦄ := by
  unfold datagram.contains_v6
  refine WP.spec_mono (contains_v6_loop_spec addrs target addrs.length 0#usize (by simp)) ?_
  intro b hb
  rw [hb, List.mem_map]
  constructor
  · rintro ⟨j, -, hj, a, ha, heq⟩
    exact ⟨.V6 a, List.mem_of_getElem? ha, heq⟩
  · rintro ⟨x, hx, heq⟩
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hx
    cases x with
    | V4 a =>
      have hl := congrArg List.length heq
      simp at hl
    | V6 a =>
      exact ⟨j, Nat.zero_le _, hj, a, by rw [List.getElem?_eq_getElem hj, hget], heq⟩

private theorem has_any_v4_loop_spec (addrs : Slice datagram.IpAddress) :
    ∀ (n : Nat) (i : Usize), i.val + n = addrs.length →
      datagram.has_any_v4_loop addrs i ⦃ b =>
        b = true ↔ ∃ j, i.val ≤ j ∧ j < addrs.length ∧ ∃ a, addrs.val[j]? = some (.V4 a) ⦄
  | 0, i, h => by
    rw [datagram.has_any_v4_loop]
    have hge : ¬ (i < Slice.len addrs) := by scalar_tac
    simp only [hge, ↓reduceIte, WP.spec_ok, Bool.false_eq_true, false_iff]
    rintro ⟨j, hj1, hj2, -⟩; omega
  | n + 1, i, h => by
    rw [datagram.has_any_v4_loop]
    have hlt : i < Slice.len addrs := by scalar_tac
    have hlen : addrs.val.length = addrs.length := rfl
    simp only [hlt, ↓reduceIte]
    step as ⟨ia, hia⟩
    have his : datagram.is_v4_addr ia ⦃ r => r = true ↔ ∃ a, ia = .V4 a ⦄ := by
      unfold datagram.is_v4_addr
      cases ia <;> simp [WP.spec_ok]
    step with his as ⟨hit, hhit⟩
    cases hit with
    | true =>
      simp only [↓reduceIte, WP.spec_ok, true_iff]
      obtain ⟨a, rfl⟩ := hhit.1 rfl
      refine ⟨i.val, Nat.le_refl _, by omega, a, ?_⟩
      rw [List.getElem?_eq_getElem (by omega), ← hia]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hnot : ¬ ∃ a, ia = .V4 a := fun hx => Bool.false_ne_true (hhit.2 hx)
      step as ⟨i1, hi1⟩
      refine WP.spec_mono (has_any_v4_loop_spec addrs n i1 (by omega)) ?_
      intro b hb
      rw [hb]
      constructor
      · rintro ⟨j, hj1, hj2, a, ha⟩
        exact ⟨j, by omega, hj2, a, ha⟩
      · rintro ⟨j, hj1, hj2, a, ha⟩
        by_cases hji : j = i.val
        · subst hji
          rw [List.getElem?_eq_getElem (by omega), ← hia, Option.some.injEq] at ha
          exact absurd ⟨a, ha⟩ hnot
        · exact ⟨j, by omega, hj2, a, ha⟩

private theorem has_any_v4_spec (addrs : Slice datagram.IpAddress) :
    datagram.has_any_v4 addrs ⦃ b =>
      b = false ↔ ∀ a ∈ addrs.val.map
        (fun x => match x with | .V4 v => octs v.val | .V6 v => octs v.val), a.length ≠ 4 ⦄ := by
  unfold datagram.has_any_v4
  refine WP.spec_mono (has_any_v4_loop_spec addrs addrs.length 0#usize (by simp)) ?_
  intro b hb
  rw [Bool.eq_false_iff, ne_eq, hb]
  constructor
  · intro hno a ha
    rw [List.mem_map] at ha
    obtain ⟨x, hx, rfl⟩ := ha
    cases x with
    | V4 v =>
      obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hx
      exact absurd ⟨j, by simp, hj, v, by rw [List.getElem?_eq_getElem hj, hget]⟩ hno
    | V6 v => simp
  · rintro hall ⟨j, -, hj, v, hv⟩
    have hmem : datagram.IpAddress.V4 v ∈ addrs.val := List.mem_of_getElem? hv
    have := hall (octs v.val) (List.mem_map.2 ⟨.V4 v, hmem, rfl⟩)
    simp at this

/-- `specific_destination_valid` decides both `Udp.SpecificDestinationValid`
and `Udp.IpDelivery` (RFC 1122 3.2.1.3 and 4.1.3.5; RFC 2131 2). -/
theorem specific_destination_valid_rfc (a : datagram.Addresses) (bk : datagram.BroadcastKind)
    (sd : datagram.SpecificDestination) (iface : Slice datagram.IpAddress)
    (ctx : Udp.RecvCtx)
    (ha : same a ctx.addrs)
    (hbk : (match bk with | .Other => false | .DirectedBroadcast => true) =
      ctx.destinationIsBroadcast)
    (hsd : specSd sd = ctx.specificDestination)
    (hif : ctx.interfaceAddresses =
      iface.val.map fun x => match x with | .V4 b => octs b.val | .V6 b => octs b.val) :
    ∃ b, datagram.specific_destination_valid a bk sd iface = ok b ∧
      (b = true ↔ Udp.SpecificDestinationValid ctx) ∧
      (b = true ↔ Udp.IpDelivery ctx) := by
  have hspec : datagram.specific_destination_valid a bk sd iface ⦃ b =>
      b = true ↔ Udp.SpecificDestinationValid ctx ⦄ := by
    unfold datagram.specific_destination_valid Udp.SpecificDestinationValid
    cases a <;> cases hca : ctx.addrs <;> rw [hca] at ha
    · rename_i src dst s' d' hs' hd'
      obtain ⟨rfl, rfl⟩ := ha
      have hdir : (match bk with | .Other => ok false | .DirectedBroadcast => ok true) ⦃ d =>
          d = ctx.destinationIsBroadcast ⦄ := by
        cases bk <;> simp [WP.spec_ok, ← hbk]
      step with hdir as ⟨is_dir, his_dir⟩
      step with eq_v4_spec dst (Array.repeat 4#usize 255#u8) as ⟨is_lim, his_lim⟩
      have hlim_iff : is_lim = true ↔ octs dst.val = [255, 255, 255, 255] := by
        rw [his_lim]
        have h255 : octs (Array.repeat 4#usize 255#u8).val = [255, 255, 255, 255] := by decide
        rw [h255]
      step as ⟨first, hfirst⟩
      have hhead : ((octs dst.val).headD 0).toNat = first.val := by
        have hl4 : dst.val.length = 4 := by simp
        match hdl : dst.val, hl4 with
        | [x0, x1, x2, x3], _ =>
          simp only [hdl, List.getElem_cons_zero] at hfirst
          subst hfirst
          rfl
      have hgrp_iff : (((is_dir || is_lim) || (224#u8 <= first && first < 240#u8)) = true) ↔
          (ctx.destinationIsBroadcast = true ∨ octs dst.val = [255, 255, 255, 255] ∨
            (224 ≤ ((octs dst.val).headD 0).toNat ∧ ((octs dst.val).headD 0).toNat < 240)) := by
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, his_dir, hlim_iff, hhead]
        show (_ ∨ _) ∨ (_ ∧ _) ↔ _
        tauto
      cases hgrp : ((is_dir || is_lim) || (224#u8 <= first && first < 240#u8)) with
      | true =>
        have hg : ctx.destinationIsBroadcast = true ∨ octs dst.val = [255, 255, 255, 255] ∨
            (224 ≤ ((octs dst.val).headD 0).toNat ∧ ((octs dst.val).headD 0).toNat < 240) :=
          hgrp_iff.1 hgrp
        simp only [↓reduceIte, hg]
        cases sd with
        | None =>
          step with has_any_v4_spec iface as ⟨has4, hhas4⟩
          rw [← hif] at hhas4
          rw [← hsd]
          simp only [decide_eq_true_eq, Bool.not_eq_true, hhas4]
          constructor
          · intro hall; exact Or.inr ⟨trivial, hall⟩
          · rintro (⟨sd', hnone, -⟩ | ⟨-, hall⟩)
            · cases hnone
            · exact hall
        | V4 v =>
          refine WP.spec_mono (contains_v4_spec iface v) ?_
          intro b hb
          rw [hb, ← hif, ← hsd]
          constructor
          · intro hmem; exact Or.inl ⟨octs v.val, rfl, by simp, hmem⟩
          · rintro (⟨sd', hsome, -, hmem⟩ | ⟨hnone, -⟩)
            · cases hsome; exact hmem
            · cases hnone
        | V6 v =>
          simp only [WP.spec_ok, Bool.false_eq_true, false_iff, ← hsd]
          rintro (⟨sd', hsome, hlen, -⟩ | ⟨hnone, -⟩)
          · cases hsome; simp at hlen
          · cases hnone
      | false =>
        have hng : ¬ (ctx.destinationIsBroadcast = true ∨ octs dst.val = [255, 255, 255, 255] ∨
            (224 ≤ ((octs dst.val).headD 0).toNat ∧ ((octs dst.val).headD 0).toNat < 240)) := by
          intro h; have := hgrp_iff.2 h; rw [hgrp] at this; cases this
        simp only [Bool.false_eq_true, ↓reduceIte, hng]
        cases sd with
        | None =>
          simp [WP.spec_ok, ← hsd]
        | V4 v =>
          refine WP.spec_mono (eq_v4_spec v dst) ?_
          intro b hb; rw [hb, ← hsd]; simp
        | V6 v =>
          rw [WP.spec_ok, ← hsd]
          simp only [Bool.false_eq_true, false_iff, Option.some.injEq]
          intro heq
          have hl := congrArg List.length heq
          simp at hl
    · cases ha
    · cases ha
    · rename_i src dst s' d' hs' hd'
      obtain ⟨rfl, rfl⟩ := ha
      cases sd with
      | None => simp [WP.spec_ok, ← hsd]
      | V4 v =>
        simp only [WP.spec_ok, Bool.false_eq_true, false_iff, ← hsd, Option.some.injEq]
        intro heq
        have hl := congrArg List.length heq
        simp at hl
      | V6 v =>
        refine WP.spec_mono (eq_v6_spec v dst) ?_
        intro b hb; rw [hb, ← hsd]; simp
  obtain ⟨b, hb, hiff⟩ := UdpDatagram.ok_of_spec hspec
  exact ⟨b, hb, hiff, hiff⟩

/-! ## Full context-aware reception (`Receive`, `ReceiveRecommended`, `AcceptAllowed`,
`RejectAllowed`) -/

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
  obtain ⟨zl, hzl, hzl_iff⟩ := zero_checksum_error_rfc T inst t s rctx.addresses ctx ha he
  unfold datagram.receive
  rw [hzl, bind_ok]
  cases hsrc_c : rctx.source with
  | Invalid =>
    rw [hsrc_c] at hsrc
    simp only [bind_ok, ↓reduceIte, datagram.reject]
    have hrej : Udp.RejectAllowed ctx (octs s.val) .invalidSource := hsrc.symm
    obtain ⟨hr, hrr⟩ := reject_rec_of_zero hrej hzl_iff
    refine ⟨_, rfl, hr, hrr, hrej, fun d ⟨_, _, _, hsf, _⟩ => ?_⟩
    rw [← hsrc] at hsf; cases hsf
  | Valid =>
    rw [hsrc_c] at hsrc
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨r, hread, hread_m⟩ := UdpDatagram.read_rfc s
    rw [hread, bind_ok]
    rcases r with d | e
    · obtain ⟨hp, hlo, hoc, hdata⟩ := hread_m
      simp only [fictionet_pz.byteorder.U16.get, bind_ok]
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
        obtain ⟨bp, hbp, hbp_iff⟩ := zero_checksum_permitted_rfc T inst t rctx.addresses ctx ha dp he
        obtain ⟨ba, hba, hba_iff⟩ := zero_checksum_addresses_valid_rfc T inst t rctx.addresses ctx ha dp hav
        simp only [show (if sp = 0#u16 then ok none else ok (some sp)) =
            ok (if sp = 0#u16 then none else some sp) by split <;> rfl,
          bind_ok, hck0, ↓reduceIte, hbp]
        cases bp with
        | false =>
          have hnp : ¬ Udp.ZeroChecksumPermitted ctx dp.val := by
            intro hp'; exact Bool.false_ne_true (hbp_iff.2 hp')
          simp only [Bool.false_eq_true, ↓reduceIte, datagram.reject]
          have hrej : Udp.RejectAllowed ctx (octs s.val) .zeroChecksumIPv6 :=
            ⟨_, hp, hck_val, hnp⟩
          obtain ⟨hr, hrr⟩ := reject_rec_of_zero hrej hzl_iff
          refine ⟨_, rfl, hr, hrr, hrej, fun del ⟨h', hp', _, _, hck_cases, _⟩ => ?_⟩
          rw [hp, Option.some.injEq] at hp'; subst hp'
          rcases hck_cases with ⟨hnz, -⟩ | ⟨-, hp', -⟩
          · exact hnz hck_val
          · exact hnp hp'
        | true =>
          have hperm : Udp.ZeroChecksumPermitted ctx dp.val := hbp_iff.1 rfl
          simp only [↓reduceIte, hba, bind_ok]
          cases ba with
          | false =>
            have hna : ¬ Udp.ZeroChecksumAddressesValid ctx dp.val := by
              intro ha'; exact Bool.false_ne_true (hba_iff.2 ha')
            simp only [Bool.false_eq_true, ↓reduceIte, datagram.reject]
            have hrej : Udp.RejectAllowed ctx (octs s.val) .zeroChecksumAddresses :=
              ⟨_, hp, hck_val, hperm, hna⟩
            obtain ⟨hr, hrr⟩ := reject_rec_of_zero hrej hzl_iff
            refine ⟨_, rfl, hr, hrr, hrej, fun del ⟨h', hp', _, _, hck_cases, _⟩ => ?_⟩
            rw [hp, Option.some.injEq] at hp'; subst hp'
            rcases hck_cases with ⟨hnz, -⟩ | ⟨-, -, ha', -⟩
            · exact hnz hck_val
            · exact hna ha'
          | true =>
            have haddr_ok : Udp.ZeroChecksumAddressesValid ctx dp.val := hba_iff.1 rfl
            have href_eq : datagram.refuses_no_checksum rctx = ok (Udp.RefusesNoChecksum ctx) := by
              unfold datagram.refuses_no_checksum Udp.RefusesNoChecksum
              cases ha_c : rctx.addresses <;> rw [ha_c] at ha <;>
                cases hca : ctx.addrs <;> rw [hca] at ha
              · cases hnc_c : rctx.no_checksum <;> rw [hnc_c] at hnc <;>
                  simp [Udp.IpAddrs.isV6, ← hnc]
              · cases ha
              · cases ha
              · simp [Udp.IpAddrs.isV6]
            simp only [↓reduceIte, href_eq, bind_ok]
            cases href_c : Udp.RefusesNoChecksum ctx with
            | true =>
              simp only [↓reduceIte, datagram.reject]
              have hrej : Udp.RejectAllowed ctx (octs s.val) .noChecksumRefused :=
                ⟨_, hp, hck_val, hperm, href_c⟩
              obtain ⟨hr, hrr⟩ := reject_rec_of_zero hrej hzl_iff
              refine ⟨_, rfl, hr, hrr, hrej, fun del ⟨h', hp', _, _, hck_cases, _⟩ => ?_⟩
              rw [hp, Option.some.injEq] at hp'; subst hp'
              rcases hck_cases with ⟨hnz, -⟩ | ⟨-, -, -, hrf, -⟩
              · exact hnz hck_val
              · rw [href_c] at hrf; cases hrf
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hacc : Udp.AcceptAllowed ctx (octs s.val)
                  (specDel (datagram.Received.mk (if sp = 0#u16 then none else some sp)
                    dp d.data rctx.addresses false rctx.specific_destination) ctx) :=
                ⟨_, hp, hlo, hsrc.symm, Or.inr ⟨hck_val, hperm, haddr_ok, href_c, rfl⟩,
                  hreply, rfl, hdata, rfl, hsd, hdel⟩
              exact ⟨_, rfl, hacc, Udp.acceptRecommended hacc, hacc, ha⟩
      · have hck_nz : ck.val ≠ Udp.noChecksum := by
          intro h0; exact hck0 (UScalar.eq_of_val_eq (by simpa [Udp.noChecksum] using h0))
        obtain ⟨r', hr', hm'⟩ := UdpDatagram.verify_rfc s rctx.addresses ctx ha
        rw [hread, Result.ok.injEq] at hr'; subst hr'
        obtain ⟨bv, hbv, hbv_iff, hbv_rej⟩ := hm'
        simp only [show (if sp = 0#u16 then ok none else ok (some sp)) =
            ok (if sp = 0#u16 then none else some sp) by split <;> rfl,
          bind_ok, hck0, ↓reduceIte, hbv]
        cases bv with
        | true =>
          simp only [↓reduceIte]
          have hcm : Udp.ChecksumMatches ctx (octs s.val) ⟨sp.val, dp.val,
              (core.num.U16.from_be_bytes d.header.length).val, ck.val⟩ := hbv_iff.1 rfl
          have hacc : Udp.AcceptAllowed ctx (octs s.val)
              (specDel (datagram.Received.mk (if sp = 0#u16 then none else some sp)
                dp d.data rctx.addresses true rctx.specific_destination) ctx) :=
            ⟨_, hp, hlo, hsrc.symm, Or.inl ⟨hck_nz, hcm, rfl⟩,
              hreply, rfl, hdata, rfl, hsd, hdel⟩
          exact ⟨_, rfl, hacc, Udp.acceptRecommended hacc, hacc, ha⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, datagram.reject]
          have hrej : Udp.RejectAllowed ctx (octs s.val) .checksumMismatch := hbv_rej rfl hck_nz
          obtain ⟨hr, hrr⟩ := reject_rec_of_zero hrej hzl_iff
          refine ⟨_, rfl, hr, hrr, hrej, fun del ⟨h', hp', _, _, hck_cases, _⟩ => ?_⟩
          rw [hp, Option.some.injEq] at hp'; subst hp'
          rcases hck_cases with ⟨-, hcm, -⟩ | ⟨h0, -⟩
          · exact Bool.false_ne_true (hbv_iff.2 hcm)
          · exact hck_nz h0
    · obtain ⟨hno, hrej_all⟩ := hread_m
      cases e with
      | Short =>
        simp only [datagram.reject]
        have hrej := hrej_all ctx
        obtain ⟨hr, hrr⟩ := reject_rec_of_zero hrej hzl_iff
        exact ⟨_, rfl, hr, hrr, hrej, fun del ⟨h', hp', hlo', _⟩ => hno ⟨h', hp', hlo'⟩⟩
      | Length =>
        simp only [datagram.reject]
        have hrej := hrej_all ctx
        obtain ⟨hr, hrr⟩ := reject_rec_of_zero hrej hzl_iff
        exact ⟨_, rfl, hr, hrr, hrej, fun del ⟨h', hp', hlo', _⟩ => hno ⟨h', hp', hlo'⟩⟩
      | Exceeds =>
        simp only [datagram.reject]
        have hrej := hrej_all ctx
        obtain ⟨hr, hrr⟩ := reject_rec_of_zero hrej hzl_iff
        exact ⟨_, rfl, hr, hrr, hrej, fun del ⟨h', hp', hlo', _⟩ => hno ⟨h', hp', hlo'⟩⟩

/-! ## Sending: routing header, checksum omission (`MayOmitChecksum`),
and recommended encoding (`EncodesRecommended`) -/

private theorem routing_addresses_spec (a : datagram.Addresses) (addrs : Udp.IpAddrs)
    (ha : same a addrs)
    (route : Slice (Std.Array U8 16#usize)) (segLeft : Usize)
    (sroute : List Udp.Ipv6Address) (sseg : Nat)
    (hroute : route.val.map (fun x => octs x.val) = sroute.map Subtype.val)
    (hseg : segLeft.val = sseg) :
    datagram.routing_addresses a route segLeft ⦃ a' =>
      same a' (Udp.routingAddrs addrs sroute sseg) ⦄ := by
  unfold datagram.routing_addresses Udp.routingAddrs
  by_cases h0 : segLeft = 0#usize
  · have hs0 : ¬ (0 < sseg) := by rw [← hseg, h0]; decide
    simp only [h0, ↓reduceIte, hs0, WP.spec_ok]
    exact ha
  · have hspos : 0 < sseg := by
      have hne : segLeft.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq (by simpa using e))
      omega
    simp only [h0, ↓reduceIte, hspos]
    unfold core.slice.Slice.is_empty
    simp only [bind_ok]
    have hlen_eq : route.val.length = sroute.length := by
      have := congrArg List.length hroute
      simpa using this
    split
    · rename_i h0r
      have hemp : route.length = 0 := by scalar_tac
      have hnil : sroute = [] := List.eq_nil_of_length_eq_zero (by
        show sroute.length = 0; rw [← hlen_eq]; exact hemp)
      rw [hnil]
      simp only [WP.spec_ok, List.getLast?_nil]
      cases addrs <;> exact ha
    · rename_i hne0
      have hpos : 0 < route.length := by scalar_tac
      have hrl : route.val.length = route.length := rfl
      cases a <;> cases addrs
      · simp only [WP.spec_ok]; exact ha
      · cases ha
      · cases ha
      · rename_i src dst s' d' hs' hd'
        obtain ⟨rfl, rfl⟩ := ha
        step as ⟨idx, hidx⟩
        step as ⟨last, hlast⟩
        have hsne : sroute ≠ [] := fun h => by rw [h, List.length_nil, hrl] at hlen_eq; omega
        obtain ⟨dlast, hdlast⟩ : ∃ dlast, sroute.getLast? = some dlast := by
          cases hg : sroute.getLast? with
          | none => exact absurd (List.getLast?_eq_none_iff.1 hg) hsne
          | some x => exact ⟨x, rfl⟩
        rw [hdlast]
        refine ⟨rfl, ?_⟩
        have hgl : sroute[sroute.length - 1]'(by omega) = dlast := by
          rw [List.getLast?_eq_getElem?] at hdlast
          rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hdlast
          exact hdlast
        have hmap_idx := congrArg (fun l => l[route.length - 1]?) hroute
        have h1 : (route.val.map fun x => octs x.val)[route.length - 1]? = some (octs last.val) := by
          rw [List.getElem?_map, List.getElem?_eq_getElem (by omega)]
          have : idx.val = route.length - 1 := by simp [hidx]
          simp only [← this, ← hlast]
          rfl
        have h2 : (sroute.map Subtype.val)[route.length - 1]? = some dlast.val := by
          rw [List.getElem?_map, ← hrl, hlen_eq, List.getElem?_eq_getElem (by omega), hgl]; rfl
        rw [h1, h2, Option.some.injEq] at hmap_idx
        exact hmap_idx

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
      (b = true ↔ Udp.MayOmitChecksum ctx src.val dst.val) := by
  unfold datagram.may_omit_checksum Udp.MayOmitChecksum
  cases hreq_c : sctx.require_checksum with
  | Required =>
    rw [hreq_c] at hreq
    refine ⟨false, by simp, ?_⟩
    simp [← hreq]
  | Default =>
    rw [hreq_c] at hreq
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, ← hreq, true_and]
    cases ha_c : sctx.addresses <;> rw [ha_c] at ha <;>
      cases hca : ctx.addrs <;> rw [hca] at ha
    · cases hv4_c : sctx.ipv4_checksum <;> rw [hv4_c] at hv4 <;>
        exact ⟨_, rfl, by simp [Udp.IpAddrs.isV6, ← hv4]⟩
    · cases ha
    · cases ha
    · rw [hrecv dst, bind_ok]
      cases hrm : ctx.receiverTunnelPorts.modeAt dst.val with
      | none =>
        refine ⟨false, by simp, ?_⟩
        simp [Udp.IpAddrs.isV6]
      | some mRecv =>
        simp only [Option.map_some, hsend src, bind_ok]
        cases hsm1 : ctx.tunnelPorts.modeAt src.val with
        | none =>
          simp only [Option.map_none, bind_ok, Bool.false_eq_true, ↓reduceIte, hsend dst]
          cases hsm2 : ctx.tunnelPorts.modeAt dst.val with
          | none =>
            refine ⟨false, by simp, ?_⟩
            simp [Udp.IpAddrs.isV6]
          | some mSend =>
            simp only [Option.map_some]
            refine ⟨_, rfl, ?_⟩
            simp only [decide_eq_true_eq, Udp.IpAddrs.isV6, true_and, Bool.true_eq_false,
              false_and, false_or, Option.some.injEq, reduceCtorEq]
            constructor
            · intro heq
              exact ⟨mSend, mRecv, rfl, rfl, (hinj mSend mRecv (Or.inr hsm2) hrm).1 heq⟩
            · rintro ⟨_, _, rfl, rfl, hp⟩
              exact (hinj mSend mRecv (Or.inr hsm2) hrm).2 hp
        | some mSend1 =>
          simp only [Option.map_some, bind_ok]
          by_cases heq1 : id mSend1.assessment.protocol = id mRecv.assessment.protocol
          · have hp1 : mSend1.assessment.protocol = mRecv.assessment.protocol :=
              (hinj mSend1 mRecv (Or.inl hsm1) hrm).1 heq1
            simp only [heq1, decide_true, ↓reduceIte]
            refine ⟨true, rfl, ?_⟩
            simp only [true_iff, Udp.IpAddrs.isV6, Bool.true_eq_false, false_and, false_or, true_and]
            exact ⟨mSend1, mRecv, Or.inl rfl, rfl, hp1⟩
          · have hnp1 : mSend1.assessment.protocol ≠ mRecv.assessment.protocol :=
              fun hp => heq1 ((hinj mSend1 mRecv (Or.inl hsm1) hrm).2 hp)
            simp only [heq1, decide_false, Bool.false_eq_true, ↓reduceIte, hsend dst, bind_ok]
            cases hsm2 : ctx.tunnelPorts.modeAt dst.val with
            | none =>
              refine ⟨false, by simp, ?_⟩
              simp [Udp.IpAddrs.isV6, hnp1]
            | some mSend2 =>
              simp only [Option.map_some]
              refine ⟨_, rfl, ?_⟩
              simp only [decide_eq_true_eq, Udp.IpAddrs.isV6, Bool.true_eq_false, false_and,
                false_or, true_and, Option.some.injEq]
              constructor
              · intro heq2
                exact ⟨mSend2, mRecv, Or.inr rfl, rfl,
                  (hinj mSend2 mRecv (Or.inr hsm2) hrm).1 heq2⟩
              · rintro ⟨_, _, (rfl | rfl), rfl, hp⟩
                · exact absurd hp hnp1
                · exact (hinj mSend2 mRecv (Or.inr hsm2) hrm).2 hp

/-- `write_recommended` writes a datagram following RFC 8085 section 5.1
(nonzero source port), RFC 8200 section 8.1 (Routing header final destination),
and `Udp.MayOmitChecksum`, producing `Udp.EncodesRecommended` on success and
leaving the buffer unchanged on refusal. -/
theorem write_recommended_rfc (T : Type) (inst : datagram.SendTunnels T) (t : T)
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
  unfold datagram.write_recommended
  by_cases hsp0 : req.source_port = 0#u16
  · simp only [hsp0, ↓reduceIte]
    refine ⟨false, o, rfl, ?_, (fun h => by cases h), (fun _ => rfl)⟩
    simp
  · have hsp_nz : req.source_port.val ≠ 0 :=
      fun e => hsp0 (UScalar.eq_of_val_eq (by simpa using e))
    simp only [hsp0, ↓reduceIte]
    obtain ⟨ca, hca, hca_same⟩ := UdpDatagram.ok_of_spec
      (routing_addresses_spec sctx.addresses ctx.addrs ha route segLeft ctx.route
        ctx.routeSegmentsLeft hroute hseg)
    cases hck : req.checksum with
    | Computed =>
      rw [hca, bind_ok]
      obtain ⟨w, o', hw, hiff, henc, hno⟩ :=
        UdpDatagram.write_rfc ca ctx hca_same req.source_port req.destination_port .Computed
          (fun h => by cases h) o
      refine ⟨w, o', hw, ?_, (fun ht => ⟨henc ht, hsp_nz⟩), hno⟩
      rw [hiff]
      simp [hsp_nz]
    | Omitted =>
      obtain ⟨bm, hbm, hbm_iff⟩ :=
        may_omit_checksum_rfc T inst t sctx ctx req.source_port req.destination_port id
          ha hv4 hreq hsend hrecv hinj
      rw [hbm, bind_ok]
      cases bm with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hnom : ¬ Udp.MayOmitChecksum ctx req.source_port.val req.destination_port.val :=
          fun h => Bool.false_ne_true (hbm_iff.2 h)
        refine ⟨false, o, rfl, ?_, (fun h => by cases h), (fun _ => rfl)⟩
        simp [hnom]
      | true =>
        simp only [↓reduceIte, hca, bind_ok]
        have hom : Udp.MayOmitChecksum ctx req.source_port.val req.destination_port.val :=
          hbm_iff.1 rfl
        obtain ⟨w, o', hw, hiff, henc, hno⟩ :=
          UdpDatagram.write_rfc ca ctx hca_same req.source_port req.destination_port .Omitted
            (fun _ => hom) o
        refine ⟨w, o', hw, ?_, (fun ht => ⟨henc ht, hsp_nz⟩), hno⟩
        rw [hiff]
        simp [hsp_nz, hom]

/-! ## ICMPv6 zero-checksum origin verification (`IcmpQuote.Originated`, `IcmpActAllowed`) -/

/-- `quote_originated` decides `Udp.IcmpQuote.Originated` (RFC 6936 section 4,
item 10). -/
theorem quote_originated_rfc (T : Type) (inst : datagram.LocalPorts T) (t : T)
    (q : datagram.IcmpQuote) (localAddrs : Slice datagram.IpAddress)
    (sq : Udp.IcmpQuote) (loc : List Udp.Bytes) (sends : Nat → Prop)
    (ha : same q.addresses sq.addrs)
    (hs : q.source_port.val = sq.srcPort)
    (hloc : loc = localAddrs.val.map fun x =>
      match x with | .V4 b => octs b.val | .V6 b => octs b.val)
    (hp : ∀ p : Std.U16, ∃ b, inst.sends_from t p = ok b ∧ (b = true ↔ sends p.val)) :
    ∃ b, datagram.quote_originated inst q localAddrs t = ok b ∧
      (b = true ↔ sq.Originated loc sends) := by
  have hown : ∃ owned, (match q.addresses with
      | .V4 source _ => datagram.contains_v4 localAddrs source
      | .V6 source _ => datagram.contains_v6 localAddrs source) = ok owned ∧
      (owned = true ↔ sq.addrs.src ∈ loc) := by
    cases ha_c : q.addresses <;> rw [ha_c] at ha <;>
      cases hsq : sq.addrs <;> rw [hsq] at ha
    · obtain ⟨rfl, -⟩ := ha
      obtain ⟨b, hb, hiff⟩ := UdpDatagram.ok_of_spec (contains_v4_spec localAddrs _)
      exact ⟨b, hb, by rw [hiff, ← hloc]; rfl⟩
    · cases ha
    · cases ha
    · obtain ⟨rfl, -⟩ := ha
      obtain ⟨b, hb, hiff⟩ := UdpDatagram.ok_of_spec (contains_v6_spec localAddrs _)
      exact ⟨b, hb, by rw [hiff, ← hloc]; rfl⟩
  unfold datagram.quote_originated Udp.IcmpQuote.Originated
  obtain ⟨owned, howned, howned_iff⟩ := hown
  cases ha_c : q.addresses <;> rw [ha_c] at howned <;> simp only [howned, bind_ok]
  · cases owned with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨false, rfl, ?_⟩
      simp only [Bool.false_eq_true, false_iff, not_and]
      intro hmem _
      exact Bool.false_ne_true (howned_iff.2 hmem)
    | true =>
      simp only [↓reduceIte]
      obtain ⟨bp, hbp, hbp_iff⟩ := hp q.source_port
      rw [hbp]
      refine ⟨bp, rfl, ?_⟩
      rw [hbp_iff, hs]
      have hmem : sq.addrs.src ∈ loc := howned_iff.1 rfl
      simp [hmem]
  · cases owned with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨false, rfl, ?_⟩
      simp only [Bool.false_eq_true, false_iff, not_and]
      intro hmem _
      exact Bool.false_ne_true (howned_iff.2 hmem)
    | true =>
      simp only [↓reduceIte]
      obtain ⟨bp, hbp, hbp_iff⟩ := hp q.source_port
      rw [hbp]
      refine ⟨bp, rfl, ?_⟩
      rw [hbp_iff, hs]
      have hmem : sq.addrs.src ∈ loc := howned_iff.1 rfl
      simp [hmem]

/-- `icmp_act_allowed` implements `Udp.IcmpActAllowed` (RFC 6936 section 4,
item 10): for IPv6 packets with a zero UDP checksum, acting is allowed iff
the quoted packet originated from this node. -/
theorem icmp_act_allowed_rfc (T : Type) (inst : datagram.LocalPorts T) (t : T)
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
  unfold datagram.icmp_act_allowed Udp.IcmpActAllowed
  cases ha_c : q.addresses <;> rw [ha_c] at ha <;>
    cases hsq : sq.addrs <;> rw [hsq] at ha
  · refine ⟨true, by simp, (fun hv6 => by simp [Udp.IpAddrs.isV6] at hv6), ?_⟩
    simp [Udp.IpAddrs.isV6]
  · cases ha
  · cases ha
  · rename_i a1 a2 _ _ _ _
    simp only [bind_ok]
    cases ck with
    | Computed =>
      refine ⟨true, by simp, (fun _ hzc => by cases hzc), by simp⟩
    | Omitted =>
      have hqeq : ({ q with addresses := datagram.Addresses.V6 a1 a2 } : datagram.IcmpQuote) = q := by
        cases q; simp only [datagram.IcmpQuote.mk.injEq] at ha_c ⊢; exact ⟨ha_c.symm, trivial, trivial⟩
      simp only [bind_ok, ↓reduceIte]
      change ∃ b, datagram.quote_originated inst
          { q with addresses := datagram.Addresses.V6 a1 a2 } localAddrs t = ok b ∧ _
      rw [hqeq]
      have ha' : same q.addresses sq.addrs := by rw [ha_c, hsq]; exact ha
      obtain ⟨b, hb, hiff⟩ := quote_originated_rfc T inst t q localAddrs sq loc sends ha' hs hloc hp
      refine ⟨b, hb, (fun _ _ hbt => hiff.1 hbt), ?_⟩
      simp [Udp.IpAddrs.isV6, hiff]

end UdpContext
