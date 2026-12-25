import StackProofs.Top.Glue.PollDeviceGrantLengths
import StackProofs.Top.Glue.PollUdpColdWildcardPublicEgressTcpLowerPayload
import Ipv4Write
import Ipv6Write
import IpLayer.Top.NotOwnAnswer6

/-! # IP's `wrap` writes its own header and nothing behind it

This holds of every `wrap` that returns, whatever state IP is in. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_ip fictionet_interface_datagrams fictionet_interface_packets
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

private theorem drop_more {α : Type} {x y : List α} {a n : Nat} (same : x.drop a = y.drop a) (le : a ≤ n) :
    x.drop n = y.drop n := by
  obtain ⟨more, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [← List.drop_drop, same, List.drop_drop]

private theorem update_behind {s s' : Slice U8} {v : U8} (run : Slice.update s 0#usize v = ok s') :
    s'.val.drop 1 = s.val.drop 1 := by
  unfold Slice.update at run
  split at run
  · simp at run
  · cases Library.ok_inj run
    simp [List.drop_set]

private theorem ipv4_write_behind {out out' : Slice U8} {hdr : fictionet_proto_ip.ipv4.Outgoing} {flag : Bool}
    (run : fictionet_proto_ip.ipv4.write out hdr = ok (flag, out')) : out'.val.drop 20 = out.val.drop 20 := by
  by_cases fits : 20 ≤ out.length ∧ out.length ≤ 65535
  · obtain ⟨⟨_, _⟩, run', _, _, _, _, _, _, _, _, _, _, S, D, whole, _, _, _, s, d, _⟩ :=
      Library.ok_of_spec (Ipv4Write.write_spec out hdr fits.1 fits.2)
    cases Library.ok_inj (run.symm.trans run')
    rw [whole, List.drop_left' (by simp [Ipv4Encode.hdrList, s, d])]
  · unfold fictionet_proto_ip.ipv4.write at run
    have min : (fictionet_proto_ip.ipv4.HEADER_MIN : Usize).val = 20 := by
      unfold fictionet_proto_ip.ipv4.HEADER_MIN; rfl
    have max : (fictionet_proto_ip.ipv4.TOTAL_MAX : Usize).val = 65535 := by
      unfold fictionet_proto_ip.ipv4.TOTAL_MAX; rfl
    by_cases short : out.len < fictionet_proto_ip.ipv4.HEADER_MIN
    · simp only [short, ↓reduceIte] at run
      rw [(Library.ok_pair_inj run).2]
    · have long : out.len > fictionet_proto_ip.ipv4.TOTAL_MAX := by scalar_tac
      simp only [short, long, ↓reduceIte] at run
      rw [(Library.ok_pair_inj run).2]

private theorem ipv6_write_behind {out out' : Slice U8} {hdr : fictionet_proto_ip.ipv6.Outgoing} {flag : Bool}
    (run : fictionet_proto_ip.ipv6.write out hdr = ok (flag, out')) : out'.val.drop 40 = out.val.drop 40 := by
  have min : (fictionet_proto_ip.ipv6.HEADER : Usize).val = 40 := by unfold fictionet_proto_ip.ipv6.HEADER; rfl
  have max : (fictionet_proto_ip.ipv6.PAYLOAD_MAX : Usize).val = 65535 := by
    unfold fictionet_proto_ip.ipv6.PAYLOAD_MAX; rfl
  by_cases fits : (40 ≤ out.length ∧ out.length - 40 ≤ 65535) ∧ hdr.flow_label.val < 2 ^ 20
  · obtain ⟨⟨_, _⟩, run', _, _, whole⟩ := Library.ok_of_spec (Ipv6Write.ipv6_write_ok out hdr fits.1.1 fits.1.2 fits.2)
    cases Library.ok_inj (run.symm.trans run')
    rw [whole, List.drop_left' (by simp [Wire.length_beBytes])]
  · unfold fictionet_proto_ip.ipv6.write at run
    by_cases short : out.len < fictionet_proto_ip.ipv6.HEADER
    · simp only [short, ↓reduceIte] at run
      rw [(Library.ok_pair_inj run).2]
    · simp only [short, ↓reduceIte] at run
      obtain ⟨rest, sub, run⟩ := Library.bind_ok_inv run
      have value := UScalar.sub_equiv out.len fictionet_proto_ip.ipv6.HEADER
      rw [sub] at value
      have length : out.len.val = out.length := by simp [Slice.length]
      by_cases long : rest > fictionet_proto_ip.ipv6.PAYLOAD_MAX
      · simp only [long, ↓reduceIte] at run
        rw [(Library.ok_pair_inj run).2]
      · have flow : hdr.flow_label > 1048575#u32 := by
          by_contra small
          have within : hdr.flow_label.val ≤ 1048575 := by scalar_tac
          have bound : rest.val ≤ 65535 := by scalar_tac
          have least : 40 ≤ out.length := by scalar_tac
          have whole : out.length - 40 ≤ 65535 := by obtain ⟨_, sum, _⟩ := value; omega
          exact fits ⟨⟨least, whole⟩, by omega⟩
        simp only [long, flow, ↓reduceIte] at run
        rw [(Library.ok_pair_inj run).2]

/-- **IP's `wrap` keeps every octet behind its header.** -/
theorem ip_wrap_behind {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {ip ip' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64} {req : IpSend U32 Unit} {out out' : Slice U8}
    (h : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap mem ip now req out = ok (ip', out'))
    {n : Nat} (least : 20 ≤ n) (six : ∀ d, req.destination = .V6 d → 40 ≤ n) : out'.val.drop n = out.val.drop n := by
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap at h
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
        exact drop_more (ipv4_write_behind hw) least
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
            rw [(Library.ok_pair_inj h).2]
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨_, hu, h⟩ := Library.bind_ok_inv h
            cases (Library.ok_pair_inj h).2
            exact drop_more (update_behind hu) (by omega)
        | some _ =>
          obtain ⟨⟨_, _⟩, hw, h⟩ := Library.bind_ok_inv h
          cases (Library.ok_pair_inj h).2
          exact drop_more (ipv4_write_behind hw) least
    | V6 _ =>
      simp only [hSrc, hDst] at h
      rw [(Library.ok_pair_inj h).2]
  | V6 _ =>
    cases hDst : req.destination with
    | V4 _ =>
      simp only [hSrc, hDst] at h
      rw [(Library.ok_pair_inj h).2]
    | V6 _ =>
      simp only [hSrc, hDst] at h
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨⟨_, _⟩, hW6, h⟩ := Library.bind_ok_inv h
      cases (Library.ok_pair_inj h).2
      unfold wrap6 at hW6
      iterate 2 obtain ⟨_, _, hW6⟩ := Library.bind_ok_inv hW6
      obtain ⟨⟨_, _, _, _⟩, _, hW6⟩ := Library.bind_ok_inv hW6
      simp only [uncurry_apply_pair] at hW6
      obtain ⟨⟨_, _⟩, hw, hW6⟩ := Library.bind_ok_inv hW6
      cases (Library.ok_pair_inj hW6).2
      exact drop_more (ipv6_write_behind hw) (six _ hDst)

variable {R MB : Usize}

/-- A ready header toward an IPv6 address has the 40 octets of IPv6's. -/
theorem ip_ready_header_six {host : _} {rq : IpSend U32 Unit} {hd : layer.Header (Frame U32)}
    (ready : Host.header_for (ipMem R MB) host rq = ok (.Now hd)) {d : Std.Array U8 16#usize}
    (six : rq.destination = .V6 d) : 40 ≤ hd.len.val := by
  cases (IpEffect.header_for_effect (ipMem R MB) _ _ _).mp ready with
  | v6 _ _ header =>
    cases (IpEffect.header_to_effect _ _ _ _ _).mp header with
    | now => change 40 ≤ (v6.HEADER : Usize).val; unfold v6.HEADER fictionet_proto_ip.ipv6.HEADER; scalar_tac
  | v6Refused _ found =>
    cases (IpEffect.hop6_for_effect (ipMem R MB) _ _ _ _).mp found with
    | refused route =>
      cases (IpEffect.route6_for_effect (ipMem R MB) _ _ _ _).mp route with
      | checked _ _ _ _ _ _ _ pick =>
        cases pick with
        | lookup _ _ lookup => cases lookup with | later _ _ turned => exact absurd turned IpLayerTop.notOwnAnswer6_ne_now
  | _ => simp_all

/-- A header the layer gives now is the host's own answer. -/
theorem ip_header_ready {ip : _} {rq : IpSend U32 Unit} {head : layer.Header (Frame U32)}
    (header : (StackDriven.Prepare.ipTakes R MB).LayerInst.header ip rq = ok (.Now head, ip)) :
    Host.header_for (ipMem R MB) ip.host rq = ok (.Now head) := by
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header (ipMem R MB) ip rq = _ at header
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header at header
  obtain ⟨_, read, header⟩ := Library.bind_ok_inv header
  rw [read, (Library.ok_pair_inj header).1]

/-- What IP was given behind the header it announced is in the packet it wrote, behind that header. -/
theorem ip_wrap_keeps_body {ip ip' : _} {now : U64} {rq : IpSend U32 Unit} {out out' : Slice U8}
    {head : layer.Header (Frame U32)}
    (header : (StackDriven.Prepare.ipTakes R MB).LayerInst.header ip rq = ok (.Now head, ip))
    (ran : (StackDriven.Prepare.ipTakes R MB).LayerInst.wrap ip now rq out = ok (ip', out')) :
    out'.val.drop head.len.val = out.val.drop head.len.val := by
  have read := ip_header_ready header
  exact ip_wrap_behind ran (ip_ready_header_least_length read) fun _ six => ip_ready_header_six read six

#print axioms ip_wrap_behind
#print axioms ip_wrap_keeps_body

end StackGlue.Poll
