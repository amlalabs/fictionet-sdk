import TcpLayer.Lemmas.Handshake.Icmp.Specs.Quoted
import TcpLayer.Effect.Tcp.TransportNetwork

/-! # The quoted IP header TCP's reading builds from the typed carrier facts

`tcpQuotedHeader` writes the quoted packet's version, header length, total
length and addresses as IP parsed them. These lemmas read them back: the
family nibble, the length, the addresses `icmpQuotedPair` decodes, and for
IPv4 the Total Length and header length the old-style Path MTU estimate
reads (RFC 1191 section 5). An IPv4 header length that is not IHL x 4 for an
IHL of 5 to 15 leaves the quote without a header, so no pair.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerTopHandshakeIcmpSpecs

/-- A well-formed IPv4 header length: IHL x 4 for an IHL of 5 to 15 (RFC 791
section 3.1). -/
def WellFormedHeaderLen (n : Nat) : Prop := n % 4 = 0 ∧ 20 ≤ n ∧ n ≤ 60

private theorem drop_take_left {α : Type} (P C D : List α) (hC : C.length = 4) :
    ((P ++ C ++ D).drop P.length).take 4 = C := by
  rw [List.append_assoc, List.drop_left', List.take_left' hC]; rfl

private theorem drop_take_right {α : Type} (P D : List α) (hD : D.length = 4) :
    ((P ++ D).drop P.length).take 4 = D := by
  rw [List.drop_left' rfl, List.take_of_length_le (by omega)]

private theorem drop_take_left16 {α : Type} (P C D : List α) (hC : C.length = 16) :
    ((P ++ C ++ D).drop P.length).take 16 = C := by
  rw [List.append_assoc, List.drop_left', List.take_left' hC]; rfl

private theorem drop_take_right16 {α : Type} (P D : List α) (hD : D.length = 16) :
    ((P ++ D).drop P.length).take 16 = D := by
  rw [List.drop_left' rfl, List.take_of_length_le (by omega)]

private theorem decode_v4 (a : U32) :
    AddressesRoutes.decodeAddress false
      ((tcpOcts (core.num.U32.to_be_bytes a).val).map fun b => (⟨b.toBitVec⟩ : Wire.Byte)) =
      some (.v4 a.bv) := by
  unfold AddressesRoutes.decodeAddress
  rw [ite_eq_right Bool.false_ne_true, ite_eq_left (by simp [tcpOcts, (core.num.U32.to_be_bytes a).property])]
  rw [← u32_from_be_toNat_eq, TcpEffect.u32_from_to_be]

private theorem decode_v6 (a : U128) :
    AddressesRoutes.decodeAddress true
      ((tcpOcts (core.num.U128.to_be_bytes a).val).map fun b => (⟨b.toBitVec⟩ : Wire.Byte)) =
      some (.v6 a.bv) := by
  unfold AddressesRoutes.decodeAddress
  rw [ite_eq_left rfl, ite_eq_left (by simp [tcpOcts, (core.num.U128.to_be_bytes a).property])]
  rw [← u128_from_be_toNat_eq, TcpEffect.u128_from_to_be]

/-- The quoted IPv4 header of a well-formed quote. -/
theorem quoted_header_v4 (e : fictionet_interface_datagrams.Errored (Slice U8))
    {s d : U32} (ends : e.quoted_endpoints = .V4 s d)
    (well : WellFormedHeaderLen e.quoted_header_len.val) :
    let h := (tcpErroredOf e).originalHeader
    h.length = 20 ∧ byteAt h 0 / 16 = 4 ∧ byteAt h 0 % 16 * 4 = e.quoted_header_len.val ∧
      be16At h 2 = e.quoted_ip_len.val ∧
      AddressesRoutes.decodeAddress false (((h.drop 12).take 4).map fun b => (⟨b.toBitVec⟩ : Wire.Byte)) =
        some (.v4 s.bv) ∧
      AddressesRoutes.decodeAddress false (((h.drop 16).take 4).map fun b => (⟨b.toBitVec⟩ : Wire.Byte)) =
        some (.v4 d.bv) := by
  intro h
  obtain ⟨w0, w1, w2⟩ := well
  have hlen : e.quoted_ip_len.val < 65536 := by scalar_tac
  generalize hraw : (if e.start.val + 8 ≤ e.upper.val ∧ e.upper.val ≤ e.packet.length then
      tcpOcts (e.packet.val.slice (e.start.val + 8) e.upper.val) else []) = raw
  have hh : h = [UInt8.ofNat (0x40 + e.quoted_header_len.val / 4), raw.getD 1 0,
      UInt8.ofNat (e.quoted_ip_len.val / 256), UInt8.ofNat (e.quoted_ip_len.val % 256)] ++
      ((List.range 8).map fun i => raw.getD (4 + i) 0) ++
      tcpOcts (core.num.U32.to_be_bytes s).val ++ tcpOcts (core.num.U32.to_be_bytes d).val := by
    simp only [h, tcpErroredOf, tcpQuotedHeader, ends, hraw]
    rw [ite_eq_left ⟨w0, w1, w2⟩]
  have hS : (tcpOcts (core.num.U32.to_be_bytes s).val).length = 4 := by
    simp [tcpOcts, (core.num.U32.to_be_bytes s).property]
  have hD : (tcpOcts (core.num.U32.to_be_bytes d).val).length = 4 := by
    simp [tcpOcts, (core.num.U32.to_be_bytes d).property]
  have b0 : byteAt h 0 = 0x40 + e.quoted_header_len.val / 4 := by
    rw [hh]; simp only [byteAt, List.append_assoc, List.cons_append, List.getD_cons_zero,
      UInt8.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hh]; simp [hS, hD]
  · rw [b0]; omega
  · rw [b0]; omega
  · unfold be16At
    rw [hh]
    simp only [byteAt, List.append_assoc, List.cons_append, List.getD_cons_succ,
      List.getD_cons_zero, UInt8.toNat_ofNat']
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · have := drop_take_left
      ([UInt8.ofNat (0x40 + e.quoted_header_len.val / 4), raw.getD 1 0,
        UInt8.ofNat (e.quoted_ip_len.val / 256), UInt8.ofNat (e.quoted_ip_len.val % 256)] ++
        ((List.range 8).map fun i => raw.getD (4 + i) 0))
      (tcpOcts (core.num.U32.to_be_bytes s).val) (tcpOcts (core.num.U32.to_be_bytes d).val) hS
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
      List.length_range] at this
    rw [hh, this, decode_v4]
  · have := drop_take_right
      ([UInt8.ofNat (0x40 + e.quoted_header_len.val / 4), raw.getD 1 0,
        UInt8.ofNat (e.quoted_ip_len.val / 256), UInt8.ofNat (e.quoted_ip_len.val % 256)] ++
        ((List.range 8).map fun i => raw.getD (4 + i) 0) ++ tcpOcts (core.num.U32.to_be_bytes s).val)
      (tcpOcts (core.num.U32.to_be_bytes d).val) hD
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
      List.length_range, hS] at this
    rw [hh, this, decode_v4]

/-- A quote whose IPv4 header length is not IHL x 4 for an IHL of 5 to 15
holds no header. -/
theorem quoted_header_v4_malformed (e : fictionet_interface_datagrams.Errored (Slice U8))
    {s d : U32} (ends : e.quoted_endpoints = .V4 s d)
    (malformed : ¬ WellFormedHeaderLen e.quoted_header_len.val) :
    (tcpErroredOf e).originalHeader = [] := by
  simp only [tcpErroredOf, tcpQuotedHeader, ends]
  exact ite_eq_right malformed

/-- The quoted IPv6 header. -/
theorem quoted_header_v6 (e : fictionet_interface_datagrams.Errored (Slice U8))
    {s d : U128} (ends : e.quoted_endpoints = .V6 s d) :
    let h := (tcpErroredOf e).originalHeader
    h.length = 40 ∧ byteAt h 0 / 16 = 6 ∧
      AddressesRoutes.decodeAddress true (((h.drop 8).take 16).map fun b => (⟨b.toBitVec⟩ : Wire.Byte)) =
        some (.v6 s.bv) ∧
      AddressesRoutes.decodeAddress true (((h.drop 24).take 16).map fun b => (⟨b.toBitVec⟩ : Wire.Byte)) =
        some (.v6 d.bv) := by
  intro h
  generalize hraw : (if e.start.val + 8 ≤ e.upper.val ∧ e.upper.val ≤ e.packet.length then
      tcpOcts (e.packet.val.slice (e.start.val + 8) e.upper.val) else []) = raw
  have hh : h = [UInt8.ofNat (0x60 + (raw.getD 0 0).toNat % 16)] ++
      ((List.range 7).map fun i => raw.getD (1 + i) 0) ++
      tcpOcts (core.num.U128.to_be_bytes s).val ++ tcpOcts (core.num.U128.to_be_bytes d).val := by
    simp only [h, tcpErroredOf, tcpQuotedHeader, ends, hraw]
  have hS : (tcpOcts (core.num.U128.to_be_bytes s).val).length = 16 := by
    simp [tcpOcts, (core.num.U128.to_be_bytes s).property]
  have hD : (tcpOcts (core.num.U128.to_be_bytes d).val).length = 16 := by
    simp [tcpOcts, (core.num.U128.to_be_bytes d).property]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hh]; simp [hS, hD]
  · rw [hh]
    simp only [byteAt, List.append_assoc, List.cons_append, List.nil_append, List.getD_cons_zero,
      UInt8.toNat_ofNat']
    omega
  · have := drop_take_left16
      ([UInt8.ofNat (0x60 + (raw.getD 0 0).toNat % 16)] ++
        ((List.range 7).map fun i => raw.getD (1 + i) 0))
      (tcpOcts (core.num.U128.to_be_bytes s).val) (tcpOcts (core.num.U128.to_be_bytes d).val) hS
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
      List.length_range] at this
    rw [hh, this, decode_v6]
  · have := drop_take_right16
      ([UInt8.ofNat (0x60 + (raw.getD 0 0).toNat % 16)] ++
        ((List.range 7).map fun i => raw.getD (1 + i) 0) ++ tcpOcts (core.num.U128.to_be_bytes s).val)
      (tcpOcts (core.num.U128.to_be_bytes d).val) hD
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
      List.length_range, hS] at this
    rw [hh, this, decode_v6]

end TcpLayerTopHandshakeIcmpSpecs
