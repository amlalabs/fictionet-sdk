import DnsEncEmitDefs
import Dns.Spec.Encode
import Dns.Facts.ProtoSpec
import DnsFraming
import PzProofs

/-! # The header piece is the spec's header

The header `Message::emitter` builds from the ID, the flag word and the
four counts, written by `Piece::copy` (`Header::pz_write`), is
`Dns.Encode.header` of the header the spec reads from that ID and flag
word (RFC 1035 4.1.1). -/

open Aeneas Aeneas.Std Result fictionet_proto_dns

namespace DnsEncEmit

/-- The two octets of a 16-bit number, as `Dns.beBytes` writes them. -/
theorem beBytes_two (v : Nat) :
    Dns.beBytes 2 v = [(v / 256 % 256).toUInt8, (v % 256).toUInt8] := by
  simp [Dns.beBytes]

/-- The octets `to_be_bytes` gives, as the spec's octets. -/
theorem u16_octs (x : Std.U16) :
    (core.num.U16.to_be_bytes x).val.map (fun b : U8 => UInt8.ofBitVec b.bv) =
      Dns.beBytes 2 x.val := by
  obtain ⟨a, b, hab, hv⟩ := DnsFraming.be_octets x
  rw [hab, DnsFraming.beBytes_two, hv]

/-- Flag octet 2 of the spec's header (QR, OPCODE, AA, TC, RD), rebuilt from
the bits `Dns.decodeHeader` reads from it. -/
theorem flags_hi_all : ∀ b : Fin 256,
    Dns.Encode.bit (b.val / 128 % 2 == 1) * 128 + (b.val / 8 % 16) * 8 +
      Dns.Encode.bit (b.val / 4 % 2 == 1) * 4 + Dns.Encode.bit (b.val / 2 % 2 == 1) * 2 +
      Dns.Encode.bit (b.val % 2 == 1) = b.val := by
  decide +kernel

/-- Flag octet 3 of the spec's header (RA, Z, RCODE), rebuilt from the bits
`Dns.decodeHeader` reads from it. -/
theorem flags_lo_all : ∀ b : Fin 256,
    Dns.Encode.bit (b.val / 128 % 2 == 1) * 128 + (b.val / 16 % 8) * 16 + b.val % 16 = b.val := by
  decide +kernel

theorem flags_hi (b : Nat) (hb : b < 256) :
    Dns.Encode.bit (b / 128 % 2 == 1) * 128 + (b / 8 % 16) * 8 +
      Dns.Encode.bit (b / 4 % 2 == 1) * 4 + Dns.Encode.bit (b / 2 % 2 == 1) * 2 +
      Dns.Encode.bit (b % 2 == 1) = b :=
  flags_hi_all ⟨b, hb⟩

theorem flags_lo (b : Nat) (hb : b < 256) :
    Dns.Encode.bit (b / 128 % 2 == 1) * 128 + (b / 16 % 8) * 16 + b % 16 = b :=
  flags_lo_all ⟨b, hb⟩

/-- The header a spec `Encode.header` writes from an ID and flag word
reads back the same two-octet ID and flag word. -/
theorem encode_header_flags (id flags qd an ns ar : Nat) (hi : id < 65536) :
    Dns.Encode.header (Dns.decodeHeader (Dns.beBytes 2 id ++ Dns.beBytes 2 flags)) qd an ns ar =
      Dns.beBytes 2 id ++ Dns.beBytes 2 flags ++ Dns.beBytes 2 qd ++ Dns.beBytes 2 an ++
        Dns.beBytes 2 ns ++ Dns.beBytes 2 ar := by
  have e2 : Dns.octet (Dns.beBytes 2 id ++ Dns.beBytes 2 flags) 2 = flags / 256 % 256 := by
    simp [Dns.octet, beBytes_two, Nat.toUInt8]
  have e3 : Dns.octet (Dns.beBytes 2 id ++ Dns.beBytes 2 flags) 3 = flags % 256 := by
    simp [Dns.octet, beBytes_two, Nat.toUInt8]
  have h0 : Dns.be16 (Dns.beBytes 2 id ++ Dns.beBytes 2 flags) 0 = id := by
    simp [Dns.be16, Dns.slice, Dns.beNat, beBytes_two, Nat.toUInt8]
    omega
  simp only [Dns.Encode.header, Dns.decodeHeader, e2, e3, h0, Dns.bits, Nat.reducePow]
  rw [Nat.mod_eq_of_lt hi, flags_hi (flags / 256 % 256) (by omega),
    flags_lo (flags % 256) (by omega), beBytes_two flags]

/-- `header_octs`, with the ID and flag word as numbers. -/
theorem header_octs (bytes : Slice U8) (id flags qd an ns ar : U16) (h : dns_message.Header)
    (hh : dns_message.Header.new id flags qd an ns ar = ok h) :
    pieceOcts bytes (.Header h) =
      Dns.Encode.header (Dns.decodeHeader (Dns.beBytes 2 id.val ++ Dns.beBytes 2 flags.val))
        qd.val an.val ns.val ar.val := by
  have hn : ∀ x : Std.U16, fictionet_pz.byteorder.U16.new x = ok (core.num.U16.to_be_bytes x) :=
    fun x => Pz.u16_new x
  unfold dns_message.Header.new at hh
  simp only [hn, bind_ok, Result.ok.injEq] at hh
  subst hh
  simp only [pieceOcts, dns_message.Header.bytes, List.map_append, u16_octs]
  rw [encode_header_flags _ _ _ _ _ _ (by scalar_tac)]
  simp only [List.append_assoc]

theorem header_new_ok (a b c d e f : U16) : ∃ h, dns_message.Header.new a b c d e f = ok h := by
  unfold dns_message.Header.new
  simp only [Pz.u16_new, bind_ok]
  exact ⟨_, rfl⟩

end DnsEncEmit
