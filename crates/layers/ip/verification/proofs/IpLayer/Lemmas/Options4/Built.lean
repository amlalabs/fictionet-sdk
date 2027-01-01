import Ip.Facts.EncodeUnique
import Ipv4Encode
import IpLayer.Lemmas.Options4.Originated
import IpLayer.Lemmas.SpecFields.HostPaths
import IpLayer.Lemmas.Wire

/-! # The datagram with options, from the one without

`PutIpv4::new` with the fields of a datagram, and with the options that this host sends for some others (`Originated`),
writes the header of a datagram with these fields. When IP may build the first for a request, it may build the second for
the request with those options. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ip FictionetSpec.Ip FictionetSpec.Ip.Host IpLayerWire

set_option autoImplicit false

namespace IpLayerOptions

/-- The fields of `h` are those of the datagram `d`. -/
structure FieldsOf (h : ip.Ipv4) (d : Ipv4Datagram) : Prop where
  tos : h.traffic_class.val = d.header.tos.toNat
  identification : h.identification.val = d.header.identification.toNat
  df : h.dont_fragment = d.header.df
  mf : h.more_fragments = d.header.mf
  offset : h.fragment_offset.val = d.header.fragmentOffset.toNat
  ttl : h.ttl.val = d.header.ttl.toNat
  protocol : h.protocol.val = d.header.protocol.toNat
  src : beNat (wire h.source.val) 0 4 = d.header.src.toNat
  dst : beNat (wire h.destination.val) 0 4 = d.header.dst.toNat
  payload : h.payload_length.val = d.payload.length

theorem put_with_options {d : Ipv4Datagram} {h : ip.Ipv4} {backing : Slice U8} {area : Bytes} {sent : List U8}
    (fields : FieldsOf h d) (whole : d.header.mf = false ∧ d.header.fragmentOffset.toNat = 0)
    (inside : h.options.start.val ≤ h.options.end.val ∧ h.options.end.val ≤ backing.val.length)
    (span : (Wire.Span.mk h.options.start.val h.options.end.val).of backing.val = sent) (ok : AreaOk area)
    (origin : Originated d.header.src area (wire sent)) (short : sent.length ≤ 40) (words : sent.length % 4 = 0)
    (long : area.length = sent.length) (fits : 20 + sent.length + d.payload.length ≤ 65535) :
    ip.PutIpv4.new h backing ⦃ r => ∃ put d', r = .Ok put ∧ put.at.val = 0 ∧ put.length.val = 20 + sent.length ∧
      Ipv4Encodes d' (wire (put.bytes.val.take put.length.val) ++ d.payload) ∧ FieldsOf h d' ∧
      ∀ {cfg : HostConfig} {clockMs : Nat} {req : Send} {floorHeld : Bool}, Ipv4Built cfg clockMs req d floorHeld →
        Ipv4Built cfg clockMs { req with options := area } d' floorHeld ⦄ := by
  obtain ⟨good, originated⟩ := origin.ok ok
  have zero : ∀ k, k < (frameIpv4Options 20 (wire sent)).padding.length →
      byteAt (frameIpv4Options 20 (wire sent)).padding k = 0 := by
    intro k lt
    simp [byteAt, List.getElem?_eq_getElem lt, good.padding _ (List.getElem_mem lt)]
  obtain ⟨r, ran, built, accepts⟩ := ok_of_spec (Ipv4Encode.new_spec h backing)
  obtain ⟨put, rfl⟩ := accepts ⟨inside.1, inside.2, by rwa [span], by rwa [span], by simp [fields.offset, whole.2],
    by simp [fields.mf, whole.1], by rw [span, fields.payload]; exact fits, by rw [span]; exact good.framed,
    by rw [span]; exact zero, by rw [span]; exact good.walk⟩
  obtain ⟨z0, z2, z3, z4, z5, z6, z7, c0, c1, O, isO, at_, stop, bytes, _, _, h0, h2, h4, h6, frag, mf, sum, fe, fp,
    walk⟩ := built put rfl
  rw [span] at isO
  subst isO
  obtain ⟨d', encodes, tos, id, -, df, mf', offset, ttl, protocol, src, dst, payload, -, -, options⟩ :=
    Ipv4Encode.encodes_of z0 h.traffic_class z2 z3 z4 z5 z6 z7 h.ttl h.protocol c0 c1 h.source.val h.destination.val O
      d.payload h.dont_fragment h.more_fragments h.fragment_offset.val (by simp) (by simp) short words h0
      (by rw [← fields.payload]; exact h2) h6 frag (by rw [← fields.payload]; exact mf) sum fe fp walk
  rw [ran, WP.spec_ok]
  refine ⟨put, d', rfl, at_, stop, by rw [bytes]; exact encodes,
    ⟨tos.symm, h4.symm.trans id.symm, df.symm, mf'.symm, offset.symm, ttl.symm, protocol.symm, src.symm, dst.symm,
      fields.payload.trans (congrArg List.length payload.symm)⟩, fun {_ clockMs _ _} plain => ?_⟩
  have facts := plain.fields
  have src : d'.header.src = d.header.src := BitVec.eq_of_toNat_eq (src.trans fields.src)
  have dst : d'.header.dst = d.header.dst := BitVec.eq_of_toNat_eq (dst.trans fields.dst)
  have ttl : d'.header.ttl = d.header.ttl := BitVec.eq_of_toNat_eq (ttl.trans fields.ttl)
  have protocol : d'.header.protocol = d.header.protocol := BitVec.eq_of_toNat_eq (protocol.trans fields.protocol)
  have options : d'.header.options = (frameIpv4Options 20 (wire O)).items.map (decodeIpv4Option ·.2) := by
    rw [← wire_eq, Ipv4Encode.interpret_ok _ true fun p r m => good.option (p, r) m] at options
    simpa [Except.map, Function.comp_def] using options.symm
  exact Ipv4BuiltFields.spec
    { ipv4 := facts.ipv4, source_len := facts.source_len, destination_len := facts.destination_len
      src_eq := src.trans facts.src_eq, dst_eq := dst.trans facts.dst_eq
      protocol_eq := by rw [protocol]; exact facts.protocol_eq
      tos_eq := by rw [tos, fields.tos]; exact facts.tos_eq
      ttl_eq := by rw [ttl]; exact facts.ttl_eq
      df_honored := by rw [df, fields.df]; exact facts.df_honored
      mf_clear := mf'.trans (fields.mf.trans whole.1), offset_zero := offset.trans (fields.offset.trans whole.2)
      payload_eq := payload.trans facts.payload_eq
      options := ⟨_, none, ok.request, options ▸ facts.src_eq ▸ originated clockMs⟩
      total_length := by
        show _ = 20 + area.length + _
        rw [(Witness.size_of_encodes encodes).1, long, ← facts.payload_eq]
        simp [Ipv4Encode.hdrList]
        omega
      encodes := ⟨_, encodes⟩
      may_send := by
        have may := facts.may_send
        unfold Ipv4HostMaySend at may ⊢
        rwa [src, dst, ttl, protocol] }

end IpLayerOptions
