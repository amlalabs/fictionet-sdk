import IpLayer.Top.HostWrap
import CoreProofs.Lemmas.CountedLength

/-! # IP writes a header in place

Its `wrap` gives back as many octets as it was given. Every write goes back through a range of the same buffer, so no
bound on the text is needed. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace StackGlue.Poll

private theorem slice_update_length {s s' : Slice U8} {k : Usize} {v : U8}
    (h : Slice.update s k v = ok s') : s'.length = s.length := by
  unfold Slice.update at h
  split at h
  · simp at h
  · cases Library.ok_inj h
    simp [Slice.length]

private theorem ipv4_put64_length {out out' : Slice U8} {idx : Usize} {v : U64}
    (h : fictionet_proto_ip.ipv4.put64 out idx v = ok out') :
    out'.length = out.length := by
  unfold fictionet_proto_ip.ipv4.put64 at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨_, _⟩, h0, h⟩ := Library.bind_ok_inv h
  iterate 2 obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨s2, _, h⟩ := Library.bind_ok_inv h
  cases Library.ok_inj h
  exact (Counted.len_index_mut_range h0).2.2 s2

private theorem ipv4_put32_length {out out' : Slice U8} {idx : Usize} {v : U32}
    (h : fictionet_proto_ip.ipv4.put32 out idx v = ok out') :
    out'.length = out.length := by
  unfold fictionet_proto_ip.ipv4.put32 at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨_, _⟩, h0, h⟩ := Library.bind_ok_inv h
  iterate 2 obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨s2, _, h⟩ := Library.bind_ok_inv h
  cases Library.ok_inj h
  exact (Counted.len_index_mut_range h0).2.2 s2

private theorem ipv4_write_length {out out' : Slice U8} {hdr : fictionet_proto_ip.ipv4.Outgoing} {okFlag : Bool}
    (h : fictionet_proto_ip.ipv4.write out hdr = ok (okFlag, out')) :
    out'.length = out.length := by
  unfold fictionet_proto_ip.ipv4.write at h
  by_cases hMin : out.len < fictionet_proto_ip.ipv4.HEADER_MIN
  · simp only [hMin, ↓reduceIte] at h
    exact congrArg Slice.length (Library.ok_pair_inj h).2.symm
  · simp only [hMin, ↓reduceIte] at h
    by_cases hMax : out.len > fictionet_proto_ip.ipv4.TOTAL_MAX
    · simp only [hMax, ↓reduceIte] at h
      exact congrArg Slice.length (Library.ok_pair_inj h).2.symm
    · simp only [hMax, ↓reduceIte] at h
      iterate 33 obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨_, hP1, h⟩ := Library.bind_ok_inv h
      iterate 7 obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨_, hP2, h⟩ := Library.bind_ok_inv h
      obtain ⟨_, hP3, h⟩ := Library.bind_ok_inv h
      cases (Library.ok_pair_inj h).2
      exact (ipv4_put32_length hP3).trans ((ipv4_put64_length hP2).trans (ipv4_put64_length hP1))

private theorem ipv6_write_length {out out' : Slice U8} {hdr : fictionet_proto_ip.ipv6.Outgoing} {okFlag : Bool}
    (h : fictionet_proto_ip.ipv6.write out hdr = ok (okFlag, out')) :
    out'.length = out.length := by
  unfold fictionet_proto_ip.ipv6.write at h
  by_cases hMin : out.len < fictionet_proto_ip.ipv6.HEADER
  · simp only [hMin, ↓reduceIte] at h
    exact congrArg Slice.length (Library.ok_pair_inj h).2.symm
  · simp only [hMin, ↓reduceIte] at h
    obtain ⟨i2, _, h⟩ := Library.bind_ok_inv h
    by_cases hMax : i2 > fictionet_proto_ip.ipv6.PAYLOAD_MAX
    · simp only [hMax, ↓reduceIte] at h
      exact congrArg Slice.length (Library.ok_pair_inj h).2.symm
    · simp only [hMax, ↓reduceIte] at h
      by_cases hFlow : hdr.flow_label > 1048575#u32
      · simp only [hFlow, ↓reduceIte] at h
        exact congrArg Slice.length (Library.ok_pair_inj h).2.symm
      · simp only [hFlow, ↓reduceIte] at h
        iterate 2 obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
        obtain ⟨_, hPut, h⟩ := Library.bind_ok_inv h
        cases (Library.ok_pair_inj h).2
        unfold fictionet_proto_ip.ipv6.put_fixed at hPut
        iterate 4 obtain ⟨_, _, hPut⟩ := Library.bind_ok_inv hPut
        obtain ⟨⟨_, _⟩, h0, hPut⟩ := Library.bind_ok_inv hPut
        iterate 2 obtain ⟨_, _, hPut⟩ := Library.bind_ok_inv hPut
        obtain ⟨s2, _, hPut⟩ := Library.bind_ok_inv hPut
        obtain ⟨⟨_, _⟩, h1, hPut⟩ := Library.bind_ok_inv hPut
        iterate 2 obtain ⟨_, _, hPut⟩ := Library.bind_ok_inv hPut
        obtain ⟨s5, _, hPut⟩ := Library.bind_ok_inv hPut
        obtain ⟨_, hU3, hPut⟩ := Library.bind_ok_inv hPut
        obtain ⟨_, hU4, hPut⟩ := Library.bind_ok_inv hPut
        obtain ⟨⟨_, _⟩, h2, hPut⟩ := Library.bind_ok_inv hPut
        iterate 2 obtain ⟨_, _, hPut⟩ := Library.bind_ok_inv hPut
        obtain ⟨s8, _, hPut⟩ := Library.bind_ok_inv hPut
        obtain ⟨⟨_, _⟩, h3, hPut⟩ := Library.bind_ok_inv hPut
        iterate 2 obtain ⟨_, _, hPut⟩ := Library.bind_ok_inv hPut
        obtain ⟨s11, _, hPut⟩ := Library.bind_ok_inv hPut
        cases Library.ok_inj hPut
        exact ((Counted.len_index_mut_range h3).2.2 s11).trans
          (((Counted.len_index_mut_range h2).2.2 s8).trans
            ((slice_update_length hU4).trans ((slice_update_length hU3).trans
              (((Counted.len_index_mut_range h1).2.2 s5).trans
                ((Counted.len_index_mut_range h0).2.2 s2)))))

/-- `Host.wrap` gives back as many octets as it was given. -/
theorem host_wrap_length {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {host host' : fictionet_layer_ip.Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {now : U64} {req : fictionet_interface_datagrams.IpSend U32 Unit} {out out' : Slice U8}
    (h : fictionet_layer_ip.Host.wrap mem host now req out = ok (host', out')) :
    out'.length = out.length := by
  unfold fictionet_layer_ip.Host.wrap at h
  iterate 2 obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  cases hSrc : req.source with
  | V4 _ =>
    cases hDst : req.destination with
    | V4 _ =>
      simp only [hSrc, hDst] at h
      iterate 3 obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨df, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨⟨_, _⟩, hw, h⟩ := Library.bind_ok_inv h
      cases (Library.ok_pair_inj h).2
      exact ipv4_write_length hw
    | V6 _ =>
      simp only [hSrc, hDst] at h
      exact congrArg Slice.length (Library.ok_pair_inj h).2.symm
  | V6 _ =>
    cases hDst : req.destination with
    | V4 _ =>
      simp only [hSrc, hDst] at h
      exact congrArg Slice.length (Library.ok_pair_inj h).2.symm
    | V6 _ =>
      simp only [hSrc, hDst] at h
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      unfold fictionet_layer_ip.wrap6 at h
      iterate 2 obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨⟨_, _, _, _⟩, _, h⟩ := Library.bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      obtain ⟨⟨_, _⟩, hw, h⟩ := Library.bind_ok_inv h
      cases (Library.ok_pair_inj h).2
      exact ipv6_write_length hw

/-- `Ip.wrap` gives back as many octets as it was given. -/
theorem ip_wrap_length {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {ip ip' : fictionet_layer_ip.Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {now : U64} {req : fictionet_interface_datagrams.IpSend U32 Unit} {out out' : Slice U8}
    (h : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap
      mem ip now req out = ok (ip', out')) :
    out'.length = out.length := by
  obtain ⟨_, _, wrote⟩ := IpLayerTop.wrap_iff.mp h
  exact host_wrap_length wrote

end StackGlue.Poll
