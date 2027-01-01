import Ip.Facts.EncodeUnique
import Ipv4Write
import PzBe
import IpLayer.Effect.Host.Wrap
import IpLayer.Effect.Options4.TakeIn

/-! # A header that IP writes, and the options that it takes in

`ipv4.write` leaves a header without options (`PlainHeader`), and `take_in` reads its fields back. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip fictionet_proto_ip FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open IpLayerWire IpEffect IpLayerTop

set_option autoImplicit false

namespace IpLayerOptions

/-- The header that `ipv4.write` leaves, and its fields as `take_in` reads them. -/
theorem written_header {out plain : Slice U8} {o : ipv4.Outgoing} (write : ipv4.write out o = ok (true, plain))
    (least : 20 ≤ out.length) (most : out.length ≤ 65535) :
    ∃ h : PlainHeader, plain.val = h.octets ++ out.val.drop 20 ∧
      ∀ {d : Ipv4Datagram}, d.header.tos.toNat = o.tos.val → d.header.identification.toNat = o.identification.val →
        d.header.df = o.dont_fragment → d.header.mf = false → d.header.fragmentOffset.toNat = 0 →
        d.header.ttl.toNat = o.ttl.val → d.header.protocol.toNat = o.protocol.val →
        d.header.src = o.source.bv → d.header.dst = o.destination.bv →
        ∀ payload stop, payload.val = d.payload.length → FieldsOf (h.anew payload stop) d := by
  obtain ⟨_, ran, -, -, t1, t0, i1, i0, f1, f0, c0, c1, S, D, is, -, id, flags, sizeS, sizeD, source, destination, -⟩ :=
    ok_of_spec (Ipv4Write.write_spec out o least most)
  cases Library.ok_inj (write.symm.trans ran)
  match S, sizeS, D, sizeD with
  | [s0, s1, s2, s3], _, [d0, d1, d2, d3], _ =>
    refine ⟨⟨o.tos, t1, t0, i1, i0, f1, f0, o.ttl, o.protocol, c0, c1, s0, s1, s2, s3, d0, d1, d2, d3⟩, is, ?_⟩
    intro d tos identification df mf offset ttl protocol src dst payload stop size
    refine ⟨tos.symm, ?_, ?_, mf.symm, offset.symm, ttl.symm, protocol.symm, ?_, ?_, size⟩
    · rw [identification, ← id]; exact Pz.be16_val i1 i0
    · rw [df]
      show (f1 &&& 64#u8 != 0#u8) = _
      generalize o.dont_fragment = set at flags
      cases set
      · obtain rfl : f1 = 0#u8 := UScalar.eq_of_val_eq (by simp at flags ⊢; omega)
        decide
      · obtain rfl : f1 = 64#u8 := UScalar.eq_of_val_eq (by simp at flags ⊢; have := f0.hBounds; simp at this; omega)
        decide
    · rw [src]; exact source
    · rw [dst]; exact destination

/-- Without options as a header holds them, IP leaves the packet as `ipv4.write` left it. -/
theorem withOptions_left {options : fictionet_interface_datagrams.Leading} {out plain : Slice U8} {o : ipv4.Outgoing}
    (now : U64) (write : ipv4.write out o = ok (true, plain)) (least : 20 ≤ out.length) (most : out.length ≤ 65535)
    (bare : optionsLength options.len.val (wire (out.val.drop 20)) = 0) :
    withOptions options plain now = ok plain := by
  unfold withOptions
  split
  · rfl
  · rename_i some_
    obtain ⟨h, is, -⟩ := written_header write least most
    have most : out.val.length ≤ 65535 := most
    refine take_in_left now is (by simp [is]; omega) (by scalar_tac) fun fit => some_ (UScalar.eq_of_val_eq ?_)
    rw [show (UScalar.cast .Usize options.len : Usize).val = options.len.val by simp] at fit
    rwa [optionsLength, ite_eq_left ⟨fit.1, fit.2.1, by simpa using fit.2.2⟩] at bare

theorem optionsLength_held {count : Nat} {unit : Bytes} (some_ : optionsLength count unit ≠ 0) :
    count % 4 = 0 ∧ count ≤ 40 ∧ count ≤ unit.length := by
  by_contra no
  exact some_ (ite_eq_right no)

/-- What IP makes of the packet it has written is a datagram of the same length, Identification, protocol and
flags. -/
theorem withOptions_encodes {options : fictionet_interface_datagrams.Leading} {out plain sent : Slice U8}
    {o : ipv4.Outgoing} {now : U64} (write : ipv4.write out o = ok (true, plain)) (least : 20 ≤ out.length)
    (most : out.length ≤ 65535) (took : withOptions options plain now = ok sent) :
    sent.length = out.length ∧ ∃ d, Ipv4Encodes d (wire sent.val) ∧ d.header.identification.toNat = o.identification.val ∧
      d.header.protocol.toNat = o.protocol.val ∧ d.header.df = o.dont_fragment ∧ d.header.mf = false ∧
      d.header.fragmentOffset.toNat = 0 := by
  have size : out.val.length = out.length := rfl
  by_cases bare : optionsLength options.len.val (wire (out.val.drop 20)) = 0
  · obtain ⟨_, ran, wrote⟩ := ok_of_spec (Ipv4Write.ipv4_header_write out o)
    cases Library.ok_inj (write.symm.trans ran)
    obtain ⟨-, -, long, -, d, encodes, -, -, -, id, -, df, mf, offset, -, protocol, -⟩ := wrote
    cases Library.ok_inj (took.symm.trans (withOptions_left now write least most bare))
    exact ⟨long, d, encodes, id, protocol, df, mf, offset⟩
  · obtain ⟨words, short, inside⟩ := optionsLength_held bare
    have count : (UScalar.cast .Usize options.len : Usize).val = options.len.val := by simp
    let rest : Slice U8 := Slice.from (out.val.take 20 ++ (out.val.drop 20).drop options.len.val) (by simp; scalar_tac)
    have long : rest.length = 20 + (out.length - 20 - options.len.val) := by simp [rest, Slice.length] at least ⊢; omega
    obtain ⟨⟨_, _⟩, wrote, rfl, -⟩ := ok_of_spec (Ipv4Write.write_spec rest o (by omega) (by omega))
    obtain ⟨_, ran, facts⟩ := ok_of_spec (Ipv4Write.ipv4_header_write rest o)
    cases Library.ok_inj (wrote.symm.trans ran)
    obtain ⟨-, -, -, -, d, -, -, -, tos, id, -, df, mf, offset, ttl, protocol, src, dst, -, payload⟩ := facts
    replace payload : d.payload = wire ((out.val.drop 20).drop options.len.val) := by
      have behind : rest.val.drop 20 = (out.val.drop 20).drop options.len.val := by
        simp only [rest, Slice.from_val]
        exact List.drop_left' (by simp; omega)
      rw [payload, ← behind]
      exact (wire_drop _ _).symm
    obtain ⟨h, is, fields⟩ := written_header write least most
    obtain ⟨_, ran, same, -, d', encodes, ⟨_, of, of'⟩, -⟩ := ok_of_spec (take_in_spec
      (count := UScalar.cast .Usize options.len) now is (by simp [is]; omega)
      (fun payload_ stop size => fields tos id df mf offset ttl protocol (BitVec.eq_of_toNat_eq src)
        (BitVec.eq_of_toNat_eq dst) payload_ stop (by rw [size, count, payload]; simp; omega))
      ⟨mf, offset⟩ (by rwa [count]) (by rwa [count]) (by simpa [count] using inside) (by rw [count, payload]))
    unfold withOptions at took
    rw [ite_eq_right fun none => bare (by simp [none, optionsLength]), ran] at took
    cases Library.ok_inj took
    exact ⟨same.trans (by simp [is]; omega), d', encodes, of'.identification.symm.trans (of.identification.trans id),
      of'.protocol.symm.trans (of.protocol.trans protocol), of'.df.symm.trans (of.df.trans df), of'.mf.symm.trans (of.mf.trans mf), of'.offset.symm.trans (of.offset.trans offset)⟩

end IpLayerOptions
