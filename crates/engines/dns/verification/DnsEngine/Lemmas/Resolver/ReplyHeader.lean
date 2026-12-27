import FictionetEngineDns
import Dns.Facts.ProtoSpec
import DnsEngine.Effect.Lib.Bind
import DnsEngine.Effect.Message.Response
import DnsEngine.Effect.Message.Opcode
import DnsEngine.Effect.Message.Id
import DnsEngine.Lemmas.Resolver.Be16
import DnsEngine.Record.Notation

/-! # The header bits the engine reads, as `rfc/dns` reads them

`response_eq_qr`, `opcode_eq_header`, `id_eq_header`: QR, OPCODE and ID as
`message::Message` reads them are the ones `Dns.decodeHeader` reads
(RFC 1035 4.1.1). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEngineNotation

namespace DnsEngineReplyLookup

variable {B : Type} {R : Std.Usize}

/-- QR, as `Dns.decodeHeader` reads it: bit 7 of octet 2. -/
theorem response_eq_qr (octInst : message.Octets B)
    (msg : message.Message B R) (bytes : Slice Std.U8) (r : Dns.Message)
    (hoct : octInst.octets msg.octets = ok bytes) (hlen : 12 ≤ bytes.length)
    (hdec : r.header = Dns.decodeHeader (wire(bytes.val))) :
    message.Message.response octInst msg = ok r.header.qr := by
  have h2lt : 2 < bytes.val.length := by change 2 < bytes.length; omega
  rw [(DnsEffect.Message.response_effect octInst msg _).mpr ⟨bytes, hoct, rfl⟩,
    List.getElem?_eq_getElem h2lt, Option.getD_some]
  set b2 := bytes.val[2]'h2lt with hb2
  have hqr : r.header.qr = ((b2.val / 128) % 2 == 1) := by
    rw [hdec]
    simp [Dns.decodeHeader, Dns.octet, List.getD,
      List.getElem?_map, List.getElem?_eq_getElem h2lt, b2]
  have hb : b2.val < 256 := by scalar_tac
  rw [hqr]
  rcases Nat.lt_or_ge b2.val 128 with h | h
  · have h1 : ¬ (128 ≤ b2.val) := by omega
    have h2 : b2.val / 128 % 2 = 0 := by omega
    simp [h1, h2]
  · have h2 : b2.val / 128 % 2 = 1 := by omega
    simp [h, h2]

/-- OPCODE, as `Dns.decodeHeader` reads it: bits 3 to 6 of octet 2. -/
theorem opcode_eq_header (octInst : message.Octets B)
    (msg : message.Message B R) (bytes : Slice Std.U8) (r : Dns.Message)
    (hoct : octInst.octets msg.octets = ok bytes) (hlen : 12 ≤ bytes.length)
    (hdec : r.header = Dns.decodeHeader (wire(bytes.val))) :
    ∃ o, message.Message.opcode octInst msg = ok o ∧ o.val = r.header.opcode.val := by
  have h2lt : 2 < bytes.val.length := by change 2 < bytes.length; omega
  have hop : r.header.opcode.val = (bytes.val[2]'h2lt).val / 8 % 16 := by
    rw [hdec]
    simp [Dns.decodeHeader, Dns.bits, Dns.octet, List.getD,
      List.getElem?_map, List.getElem?_eq_getElem h2lt]
  have hfits : (bytes.val[2]?.getD 0#u8).val / 8 % 16 < 2 ^ UScalarTy.U8.numBits := by
    simp only [UScalarTy.numBits]; omega
  obtain ⟨o, ho, hov⟩ : ∃ o : Std.U8, message.Message.opcode octInst msg = ok o ∧
      o.val = (bytes.val[2]?.getD 0#u8).val / 8 % 16 :=
    ⟨UScalar.ofNatCore _ hfits,
      (DnsEffect.Message.opcode_effect octInst msg _).mpr ⟨bytes, hoct, UScalar.ofNatCore_val_eq _⟩,
      UScalar.ofNatCore_val_eq _⟩
  refine ⟨o, ho, ?_⟩
  rw [hov, List.getElem?_eq_getElem h2lt, Option.getD_some, hop]

/-- ID, as `Dns.decodeHeader` reads it: octets 0 and 1. -/
theorem id_eq_header (octInst : message.Octets B)
    (msg : message.Message B R) (bytes : Slice Std.U8) (r : Dns.Message)
    (hoct : octInst.octets msg.octets = ok bytes) (hlen : 12 ≤ bytes.length)
    (hdec : r.header = Dns.decodeHeader (wire(bytes.val))) :
    ∃ v, message.Message.id octInst msg = ok v ∧ v.val = r.header.id.val := by
  have h0lt : 0 < bytes.val.length := by change 0 < bytes.length; omega
  have h1lt : 1 < bytes.val.length := by change 1 < bytes.length; omega
  have hb0 := (bytes.val[0]?.getD 0#u8).hBounds
  have hb1 := (bytes.val[1]?.getD 0#u8).hBounds
  have hfits : (bytes.val[0]?.getD 0#u8).val * 256 + (bytes.val[1]?.getD 0#u8).val <
      2 ^ UScalarTy.U16.numBits := by
    simp only [UScalarTy.numBits] at hb0 hb1 ⊢; omega
  obtain ⟨v, hv, hvv⟩ : ∃ v : Std.U16, message.Message.id octInst msg = ok v ∧
      v.val = (bytes.val[0]?.getD 0#u8).val * 256 + (bytes.val[1]?.getD 0#u8).val :=
    ⟨UScalar.ofNatCore _ hfits,
      (DnsEffect.Message.id_effect octInst msg _).mpr ⟨bytes, hoct, UScalar.ofNatCore_val_eq _⟩,
      UScalar.ofNatCore_val_eq _⟩
  refine ⟨v, hv, ?_⟩
  have hbe := DnsEngineReply.be16_wire bytes 0 h1lt
  have hlt : v.val < 2 ^ 16 := by scalar_tac
  have hfn : DnsNameWire.u8ToByte = (fun b : Std.U8 => UInt8.ofBitVec b.bv) := rfl
  rw [hfn] at hbe
  rw [List.getElem?_eq_getElem h0lt, List.getElem?_eq_getElem h1lt, Option.getD_some,
    Option.getD_some] at hvv
  simp only [Nat.zero_add] at hbe
  rw [hdec]
  simp only [Dns.decodeHeader, Dns.bits]
  rw [hbe, ← hvv]
  exact (Nat.mod_eq_of_lt hlt).symm

end DnsEngineReplyLookup
