import StackProofs.Top.Glue.PollLowerMatch
import StackProofs.Top.Glue.PollTcpEthernetMatch
import StackProofs.Top.Glue.PollUdpEthernetMatch

/-! # Unconditional slice-length preservation for Link, IP, and UDP TX writers

Every layer-level emit and wrap routine called by the stack's native TX emitters
preserves the length of the borrowed slice unconditionally whenever it returns
`ok`. -/

open Aeneas Aeneas.Std Result fictionet_stack fictionet_core

set_option autoImplicit false

namespace StackGlue.Poll

/-- Filling a byte slice with zeros preserves its length. -/
theorem slice_fill_zero_length {s out : Slice U8}
    (h : core.slice.Slice.fill core.clone.CloneU8 s 0#u8 = ok out) :
    out.length = s.length := by
  obtain ⟨_, hFill, hLen⟩ := Machines.Calls.fill_zero s
  cases Library.ok_inj (hFill.symm.trans h)
  simp only [Slice.length, hLen, List.length_replicate]

private theorem slice_update_length {s s' : Slice U8} {k : Usize} {v : U8}
    (h : Slice.update s k v = ok s') : s'.length = s.length := by
  unfold Slice.update at h
  split at h
  · simp at h
  · cases Library.ok_inj h
    simp [Slice.length]

/-- `Link`'s Ethernet header writer preserves slice length unconditionally. -/
theorem link_write_header_length {out out' : Slice U8}
    {dst src : Std.Array U8 6#usize} {kind : U16}
    (h : fictionet_layer_link.write_header out dst src kind = ok out') :
    out'.length = out.length := by
  unfold fictionet_layer_link.write_header at h
  obtain ⟨⟨_, _⟩, h0, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨s2, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨_, _⟩, h1, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨s5, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨_, _⟩, h2, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨s8, _, h⟩ := Library.bind_ok_inv h
  cases Library.ok_inj h
  exact ((Counted.len_index_mut_range h2).2.2 s8).trans
    (((Counted.len_index_mut_range h1).2.2 s5).trans ((Counted.len_index_mut_range h0).2.2 s2))

/-- `Link.wrap_resolved` preserves slice length unconditionally. -/
theorem link_wrap_resolved_length {M A N O N6 R6 D6 OW OWU : Type}
    {mem : fictionet_layer_link.memory.Memory M A N O N6 R6 D6 OW OWU}
    {l l' : fictionet_layer_link.Link M A N O N6 R6 D6 OW OWU}
    {now : U64} {req : fictionet_interface_packets.Frame U32}
    {dst : Std.Array U8 6#usize} {out out' : Slice U8}
    (h : fictionet_layer_link.Link.wrap_resolved mem l now req dst out = ok (l', out')) :
    out'.length = out.length := by
  unfold fictionet_layer_link.Link.wrap_resolved at h
  obtain ⟨⟨_, b⟩, _, h⟩ := Library.bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  cases b with
  | true =>
    simp only [↓reduceIte] at h
    exact congrArg Slice.length (Library.ok_pair_inj h).2.symm
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases hHop : req.next_hop with
    | V4 _ =>
      simp only [hHop] at h
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨_, hw, h⟩ := Library.bind_ok_inv h
      cases (Library.ok_pair_inj h).2
      exact link_write_header_length hw
    | V6 _ =>
      simp only [hHop] at h
      iterate 4 obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨_, hw, h⟩ := Library.bind_ok_inv h
      cases (Library.ok_pair_inj h).2
      exact link_write_header_length hw

/-- `Link.wrap` preserves slice length unconditionally. -/
theorem link_wrap_length {M A N O N6 R6 D6 OW OWU : Type}
    {mem : fictionet_layer_link.memory.Memory M A N O N6 R6 D6 OW OWU}
    {l l' : fictionet_layer_link.Link M A N O N6 R6 D6 OW OWU}
    {now : U64} {req : fictionet_interface_packets.Frame U32} {out out' : Slice U8}
    (h : fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap
      mem l now req out = ok (l', out')) :
    out'.length = out.length := by
  unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap at h
  obtain ⟨⟨_, b⟩, _, h⟩ := Library.bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  cases b with
  | true =>
    simp only [↓reduceIte] at h
    exact congrArg Slice.length (Library.ok_pair_inj h).2.symm
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨⟨o, _⟩, _, h⟩ := Library.bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    cases o with
    | none => exact congrArg Slice.length (Library.ok_pair_inj h).2.symm
    | some _ => exact link_wrap_resolved_length h

private theorem link_write_arp_length {M A N O N6 R6 D6 OW OWU : Type}
    {mem : fictionet_layer_link.memory.Memory M A N O N6 R6 D6 OW OWU}
    {l : fictionet_layer_link.Link M A N O N6 R6 D6 OW OWU}
    {arp : fictionet_layer_link.ArpOut} {out out' : Slice U8}
    (h : fictionet_layer_link.Link.write_arp mem l arp out = ok out') :
    out'.length = out.length := by
  unfold fictionet_layer_link.Link.write_arp at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨out1, hw, h⟩ := Library.bind_ok_inv h
  iterate 6 obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨o, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨out2, ho, h⟩ := Library.bind_ok_inv h
  have hOut2Len : out2.length = out1.length := by
    cases o with
    | none => exact congrArg Slice.length (Library.ok_inj ho).symm
    | some _ =>
      obtain ⟨_, _, ho⟩ := Library.bind_ok_inv ho
      obtain ⟨⟨_, _⟩, h0, ho⟩ := Library.bind_ok_inv ho
      obtain ⟨⟨_, _, s6⟩, _, ho⟩ := Library.bind_ok_inv ho
      cases Library.ok_inj ho
      exact (Counted.len_index_mut_range h0).2.2 s6
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨_, _⟩, h1, h⟩ := Library.bind_ok_inv h
  obtain ⟨s5, _, h⟩ := Library.bind_ok_inv h
  cases Library.ok_inj h
  exact ((Counted.len_index_mut_range_from h1).2 s5).trans (hOut2Len.trans (link_write_header_length hw))

private theorem link_emit_dad_length {M A N O N6 R6 D6 OW OWU : Type}
    {mem : fictionet_layer_link.memory.Memory M A N O N6 R6 D6 OW OWU}
    {l l' : fictionet_layer_link.Link M A N O N6 R6 D6 OW OWU}
    {now : U64} {idx : Usize} {out out' : Slice U8}
    (h : fictionet_layer_link.discovery.Link.emit_dad mem l now idx out = ok (l', out')) :
    out'.length = out.length := by
  unfold fictionet_layer_link.discovery.Link.emit_dad at h
  iterate 3 obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, hw, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨_, _⟩, h0, h⟩ := Library.bind_ok_inv h
  obtain ⟨s2, _, h⟩ := Library.bind_ok_inv h
  iterate 6 obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  cases (Library.ok_pair_inj h).2
  exact ((Counted.len_index_mut_range_from h0).2 s2).trans (link_write_header_length hw)

private theorem link_emit_rs_length {M A N O N6 R6 D6 OW OWU : Type}
    {mem : fictionet_layer_link.memory.Memory M A N O N6 R6 D6 OW OWU}
    {l l' : fictionet_layer_link.Link M A N O N6 R6 D6 OW OWU}
    {now : U64} {out out' : Slice U8}
    (h : fictionet_layer_link.discovery.Link.emit_rs mem l now out = ok (l', out')) :
    out'.length = out.length := by
  unfold fictionet_layer_link.discovery.Link.emit_rs at h
  iterate 3 obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, hw, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨_, b0⟩, h0, h⟩ := Library.bind_ok_inv h
  obtain ⟨s1, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨out2, _⟩, hBr, h⟩ := Library.bind_ok_inv h
  dsimp only at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  have hEq : out2 = out' := (Library.ok_pair_inj h).2
  have hOut2 : out2 = b0 s1 := by
    split at hBr
    · obtain ⟨_, _, hBr⟩ := Library.bind_ok_inv hBr
      obtain ⟨_, _, hBr⟩ := Library.bind_ok_inv hBr
      exact (Library.ok_pair_inj hBr).1.symm
    · exact (Library.ok_pair_inj hBr).1.symm
  rw [← hEq, hOut2]
  exact ((Counted.len_index_mut_range_from h0).2 s1).trans (link_write_header_length hw)

private theorem link_emit_ns_length {M A N O N6 R6 D6 OW OWU : Type}
    {mem : fictionet_layer_link.memory.Memory M A N O N6 R6 D6 OW OWU}
    {l l' : fictionet_layer_link.Link M A N O N6 R6 D6 OW OWU}
    {now : U64} {place : Usize} {out out' : Slice U8}
    (h : fictionet_layer_link.discovery.Link.emit_ns mem l now place out = ok (l', out')) :
    out'.length = out.length := by
  unfold fictionet_layer_link.discovery.Link.emit_ns at h
  iterate 3 obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨e, _, _⟩, _, h⟩ := Library.bind_ok_inv h
  dsimp only at h
  obtain ⟨_, hw, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨_, b0⟩, h0, h⟩ := Library.bind_ok_inv h
  obtain ⟨s2, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨out2, _⟩, hBr, h⟩ := Library.bind_ok_inv h
  iterate 4 obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  have hEq : out2 = out' := (Library.ok_pair_inj h).2
  have hOut2 : out2 = b0 s2 := by
    cases hReach : e.reach with
    | Incomplete | Reachable | Delay | Probe =>
      simp only [hReach] at hBr
      obtain ⟨_, _, hBr⟩ := Library.bind_ok_inv hBr
      obtain ⟨_, _, hBr⟩ := Library.bind_ok_inv hBr
      exact (Library.ok_pair_inj hBr).1.symm
    | Stale =>
      simp only [hReach] at hBr
      exact (Library.ok_pair_inj hBr).1.symm
  rw [← hEq, hOut2]
  exact ((Counted.len_index_mut_range_from h0).2 s2).trans (link_write_header_length hw)

/-- `Link.emit` preserves slice length unconditionally. -/
theorem link_emit_length {M A N O N6 R6 D6 OW OWU : Type}
    {mem : fictionet_layer_link.memory.Memory M A N O N6 R6 D6 OW OWU}
    {l l' : fictionet_layer_link.Link M A N O N6 R6 D6 OW OWU}
    {now : U64} {out out' : Slice U8}
    (h : fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit
      mem l now out = ok (l', out')) :
    out'.length = out.length := by
  unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit at h
  obtain ⟨l1, _, h⟩ := Library.bind_ok_inv h
  by_cases hZero : l1.owed_len = 0#usize
  · simp only [hZero, ↓reduceIte] at h
    obtain ⟨⟨b, _, out1⟩, hNd, h⟩ := Library.bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    have hNdLen : out1.length = out.length := by
      unfold fictionet_layer_link.discovery.Link.write_nd_ready at hNd
      obtain ⟨dad, _, hNd⟩ := Library.bind_ok_inv hNd
      by_cases hDad : dad < l1.nd.own_len
      · simp only [hDad, ↓reduceIte] at hNd
        obtain ⟨⟨_, _⟩, hEmit, hNd⟩ := Library.bind_ok_inv hNd
        have hEq := (Prod.mk.inj (Library.ok_pair_inj hNd).2).2
        rw [← hEq]
        exact link_emit_dad_length hEmit
      · simp only [hDad, ↓reduceIte] at hNd
        obtain ⟨ns, _, hNd⟩ := Library.bind_ok_inv hNd
        obtain ⟨cl, _, hNd⟩ := Library.bind_ok_inv hNd
        by_cases hNs : ns < cl
        · simp only [hNs, ↓reduceIte] at hNd
          obtain ⟨⟨_, _⟩, hEmit, hNd⟩ := Library.bind_ok_inv hNd
          have hEq := (Prod.mk.inj (Library.ok_pair_inj hNd).2).2
          rw [← hEq]
          exact link_emit_ns_length hEmit
        · simp only [hNs, ↓reduceIte] at hNd
          obtain ⟨rs, _, hNd⟩ := Library.bind_ok_inv hNd
          cases rs with
          | true =>
            simp only [↓reduceIte] at hNd
            obtain ⟨⟨_, _⟩, hEmit, hNd⟩ := Library.bind_ok_inv hNd
            have hEq := (Prod.mk.inj (Library.ok_pair_inj hNd).2).2
            rw [← hEq]
            exact link_emit_rs_length hEmit
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hNd
            exact congrArg Slice.length (Prod.mk.inj (Library.ok_pair_inj hNd).2).2.symm
    cases b with
    | true =>
      simp only [↓reduceIte] at h
      cases (Library.ok_pair_inj h).2
      exact hNdLen
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      unfold fictionet_layer_link.Link.write_request at h
      obtain ⟨at', _, h⟩ := Library.bind_ok_inv h
      obtain ⟨nlen, _, h⟩ := Library.bind_ok_inv h
      by_cases hAt : at' = nlen
      · simp only [hAt, ↓reduceIte] at h
        cases (Library.ok_pair_inj h).2
        exact hNdLen
      · simp only [hAt, ↓reduceIte] at h
        iterate 7 obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
        obtain ⟨_, hArp, h⟩ := Library.bind_ok_inv h
        obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
        cases (Library.ok_pair_inj h).2
        exact (link_write_arp_length hArp).trans hNdLen
  · simp only [hZero, ↓reduceIte] at h
    obtain ⟨⟨owed, _⟩, _, h⟩ := Library.bind_ok_inv h
    cases owed with
    | Arp _ =>
      obtain ⟨_, hArp, h⟩ := Library.bind_ok_inv h
      cases (Library.ok_pair_inj h).2
      exact link_write_arp_length hArp
    | Nd _ =>
      obtain ⟨_, hw, h⟩ := Library.bind_ok_inv h
      obtain ⟨⟨_, _⟩, h0, h⟩ := Library.bind_ok_inv h
      obtain ⟨s1, _, h⟩ := Library.bind_ok_inv h
      cases (Library.ok_pair_inj h).2
      exact ((Counted.len_index_mut_range_from h0).2 s1).trans (link_write_header_length hw)

/-- `Ip.emit` preserves slice length unconditionally. -/
theorem ip_emit_length {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {ip ip' : fictionet_layer_ip.Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {now : U64} {out out' : Slice U8}
    (h : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit
      mem ip now out = ok (ip', out')) :
    out'.length = out.length := by
  unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit at h
  obtain ⟨⟨_, host⟩, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨_, _⟩, hPop, h⟩ := Library.bind_ok_inv h
  cases (Library.ok_pair_inj h).2
  unfold fictionet_layer_ip.icmp.Icmp.pop_into at hPop
  by_cases hZero : host.icmp.len = 0#usize
  · simp only [hZero, ↓reduceIte] at hPop
    exact congrArg Slice.length (Library.ok_pair_inj hPop).2.symm
  · simp only [hZero, ↓reduceIte] at hPop
    obtain ⟨_, _, hPop⟩ := Library.bind_ok_inv hPop
    obtain ⟨m, _, hPop⟩ := Library.bind_ok_inv hPop
    obtain ⟨_, _, hPop⟩ := Library.bind_ok_inv hPop
    obtain ⟨_, hCopy, hPop⟩ := Library.bind_ok_inv hPop
    obtain ⟨_, _, hPop⟩ := Library.bind_ok_inv hPop
    cases (Library.ok_pair_inj hPop).2
    by_cases hEq : out.len = m.len
    · simp only [hEq, ↓reduceIte] at hCopy
      iterate 3 obtain ⟨_, _, hCopy⟩ := Library.bind_ok_inv hCopy
      exact (Counted.len_copy_from_slice hCopy).1
    · simp only [hEq, ↓reduceIte] at hCopy
      exact congrArg Slice.length (Library.ok_inj hCopy).symm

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

/-- `Ip.wrap` preserves slice length unconditionally. -/
theorem ip_wrap_length {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {ip ip' : fictionet_layer_ip.Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {now : U64} {req : fictionet_interface_datagrams.IpSend U32 Unit} {out out' : Slice U8}
    (h : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap
      mem ip now req out = ok (ip', out')) :
    out'.length = out.length := by
  unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap at h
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
      cases df with
      | Set =>
        obtain ⟨⟨_, _⟩, hw, h⟩ := Library.bind_ok_inv h
        cases (Library.ok_pair_inj h).2
        exact ipv4_write_length hw
      | Clear =>
        obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
        obtain ⟨⟨o, _⟩, _, h⟩ := Library.bind_ok_inv h
        simp only [uncurry_apply_pair] at h
        cases o with
        | none =>
          obtain ⟨b, _, h⟩ := Library.bind_ok_inv h
          cases b with
          | true =>
            simp only [↓reduceIte] at h
            exact congrArg Slice.length (Library.ok_pair_inj h).2.symm
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨_, hu, h⟩ := Library.bind_ok_inv h
            cases (Library.ok_pair_inj h).2
            exact slice_update_length hu
        | some _ =>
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
      obtain ⟨⟨_, _⟩, hW6, h⟩ := Library.bind_ok_inv h
      cases (Library.ok_pair_inj h).2
      unfold fictionet_layer_ip.wrap6 at hW6
      iterate 2 obtain ⟨_, _, hW6⟩ := Library.bind_ok_inv hW6
      obtain ⟨⟨_, _, _, _⟩, _, hW6⟩ := Library.bind_ok_inv hW6
      simp only [uncurry_apply_pair] at hW6
      obtain ⟨⟨_, _⟩, hw, hW6⟩ := Library.bind_ok_inv hW6
      cases (Library.ok_pair_inj hW6).2
      exact ipv6_write_length hw

/-- `Udp.emit` preserves slice length unconditionally. -/
theorem udp_emit_length {M U P Rows Addr : Type}
    {mem : fictionet_layer_udp.memory.Memory M U P Rows Addr}
    {u u' : fictionet_layer_udp.Udp M U P Rows Addr}
    {now : U64} {out out' : Slice U8}
    (h : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit
      mem u now out = ok (u', out')) :
    out'.length = out.length := by
  unfold fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨o, _⟩, _, h⟩ := Library.bind_ok_inv h
  dsimp only at h
  cases o with
  | none => exact congrArg Slice.length (Library.ok_pair_inj h).2.symm
  | some _ =>
    obtain ⟨o1, _, h⟩ := Library.bind_ok_inv h
    cases o1 with
    | none => exact congrArg Slice.length (Library.ok_pair_inj h).2.symm
    | some _ =>
      obtain ⟨length, _, h⟩ := Library.bind_ok_inv h
      cases hNe : (out.len != length) with
      | true =>
        simp only [hNe, ↓reduceIte] at h
        exact congrArg Slice.length (Library.ok_pair_inj h).2.symm
      | false =>
        simp only [hNe, Bool.false_eq_true, ↓reduceIte] at h
        iterate 3 obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
        obtain ⟨⟨_, addrs⟩, _, h⟩ := Library.bind_ok_inv h
        obtain ⟨_, hOut1, h⟩ := Library.bind_ok_inv h
        iterate 2 obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
        cases (Library.ok_pair_inj h).2
        cases addrs with
        | none =>
          obtain ⟨⟨_, _⟩, h0, hOut1⟩ := Library.bind_ok_inv hOut1
          obtain ⟨s2, _, hOut1⟩ := Library.bind_ok_inv hOut1
          cases Library.ok_inj hOut1
          exact (Counted.len_index_mut_range_from h0).2 s2
        | some _ =>
          obtain ⟨_, _, hOut1⟩ := Library.bind_ok_inv hOut1
          obtain ⟨⟨_, _⟩, h0, hOut1⟩ := Library.bind_ok_inv hOut1
          obtain ⟨⟨_, _, s2⟩, _, hOut1⟩ := Library.bind_ok_inv hOut1
          obtain ⟨_, _, hOut1⟩ := Library.bind_ok_inv hOut1
          unfold fictionet_proto_udp.datagram.seal at hOut1
          iterate 11 obtain ⟨_, _, hOut1⟩ := Library.bind_ok_inv hOut1
          obtain ⟨⟨_, _⟩, h1, hOut1⟩ := Library.bind_ok_inv hOut1
          iterate 2 obtain ⟨_, _, hOut1⟩ := Library.bind_ok_inv hOut1
          obtain ⟨s5, _, hOut1⟩ := Library.bind_ok_inv hOut1
          cases Library.ok_inj hOut1
          exact ((Counted.len_index_mut_range_to h1).2.2 s5).trans
            ((Counted.len_index_mut_range_from h0).2 s2)

#print axioms slice_fill_zero_length
#print axioms link_write_header_length
#print axioms link_wrap_resolved_length
#print axioms link_wrap_length
#print axioms link_emit_length
#print axioms ip_emit_length
#print axioms ip_wrap_length
#print axioms udp_emit_length

end StackGlue.Poll
