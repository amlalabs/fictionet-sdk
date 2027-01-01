import IpLayer.Effect.Options4.TakeIn
import IpLayer.Top.HeaderForm
import IpLayer.Top.HeaderReady
import IpLayer.Top.HostWrap
import Ipv4Write
import Ipv6Write

/-! # IP's `wrap` writes its own header and the options in front of the unit, and nothing behind them

It gives back as many octets as it was given. This holds of every `wrap` that returns, whatever state IP is in. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip fictionet_interface_datagrams fictionet_interface_packets

set_option autoImplicit false

namespace IpLayerTop

/-- `out'` is as long as `out` and has its octets from the `n`th on. -/
private def KeepsFrom (n : Nat) (out out' : Slice U8) : Prop := out'.length = out.length ∧ out'.val.drop n = out.val.drop n

private theorem KeepsFrom.refl {n : Nat} {out : Slice U8} : KeepsFrom n out out := ⟨rfl, rfl⟩

private theorem KeepsFrom.trans {n : Nat} {out₁ out₂ out₃ : Slice U8} (first : KeepsFrom n out₁ out₂)
    (next : KeepsFrom n out₂ out₃) : KeepsFrom n out₁ out₃ :=
  ⟨next.1.trans first.1, next.2.trans first.2⟩

private theorem KeepsFrom.mono {n k : Nat} {out out' : Slice U8} (kept : KeepsFrom n out out') (le : n ≤ k) :
    KeepsFrom k out out' := by
  obtain ⟨more, rfl⟩ := Nat.exists_eq_add_of_le le
  exact ⟨kept.1, by rw [← List.drop_drop, kept.2, List.drop_drop]⟩

private theorem write4_keeps {out out' : Slice U8} {header : fictionet_proto_ip.ipv4.Outgoing} {flag : Bool}
    (run : fictionet_proto_ip.ipv4.write out header = ok (flag, out')) : KeepsFrom 20 out out' := by
  by_cases fits : 20 ≤ out.length ∧ out.length ≤ 65535
  · obtain ⟨⟨_, _⟩, run', _, length, _, _, _, _, _, _, _, _, S, D, whole, _, _, _, s, d, _⟩ :=
      Library.ok_of_spec (Ipv4Write.write_spec out header fits.1 fits.2)
    cases Library.ok_inj (run.symm.trans run')
    exact ⟨length, by rw [whole, List.drop_left' (by simp [Ipv4Encode.hdrList, s, d])]⟩
  · cases Library.ok_inj (run.symm.trans (Ipv4Write.write_false out header fits))
    exact .refl

private theorem write6_keeps {out out' : Slice U8} {header : fictionet_proto_ip.ipv6.Outgoing} {flag : Bool}
    (run : fictionet_proto_ip.ipv6.write out header = ok (flag, out')) : KeepsFrom 40 out out' := by
  by_cases fits : 40 ≤ out.length ∧ out.length - 40 ≤ 65535 ∧ header.flow_label.val < 2 ^ 20
  · obtain ⟨⟨_, _⟩, run', _, length, whole⟩ :=
      Library.ok_of_spec (Ipv6Write.ipv6_write_ok out header fits.1 fits.2.1 fits.2.2)
    cases Library.ok_inj (run.symm.trans run')
    exact ⟨length, by rw [whole, List.drop_left' (by simp [Wire.length_beBytes])]⟩
  · obtain ⟨_, run', same⟩ := Library.ok_of_spec (Ipv6Write.ipv6_write_false out header fits)
    cases Library.ok_inj (run.symm.trans run')
    cases same; exact .refl

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {ip ip' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {host host' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}
  {request : IpSend U32 Leading} {out out' : Slice U8}

/-- `wrap_bare` keeps every octet behind the header without options. -/
private theorem host_wrap_bare_keeps (run : Host.wrap_bare mem host now request out = ok (host', out')) {n : Nat}
    (least : 20 ≤ n) (six : ∀ d, request.destination = .V6 d → 40 ≤ n) : KeepsFrom n out out' := by
  unfold Host.wrap_bare at run
  iterate 2 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  cases source : request.source <;> cases destination : request.destination <;> simp only [source, destination] at run
  case V4.V4 =>
    iterate 4 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, _⟩, wrote, run⟩ := Library.bind_ok_inv run
    cases (Library.ok_pair_inj run).2
    exact (write4_keeps wrote).mono least
  case V6.V6 =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    unfold wrap6 at run
    iterate 2 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, _, _, _⟩, _, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain ⟨⟨_, _⟩, wrote, run⟩ := Library.bind_ok_inv run
    cases (Library.ok_pair_inj run).2
    exact (write6_keeps wrote).mono (six _ destination)
  all_goals cases (Library.ok_pair_inj run).2; exact .refl

private theorem host_wrap_keeps (run : Host.wrap mem host now request out = ok (host', out')) {n : Nat}
    (least : 20 + request.options.len.val ≤ n) (six : ∀ d, request.destination = .V6 d → 40 ≤ n) : KeepsFrom n out out' := by
  obtain ⟨_, bare, options⟩ := IpEffect.host_wrap_effect.mp run
  have plain := host_wrap_bare_keeps bare (Nat.le_of_add_right_le least) six
  rw [IpLayerTop.withOptions] at options
  split at options
  · cases Library.ok_inj options; exact plain
  · have filled : KeepsFrom _ _ _ := IpEffect.take_in_behind options
    rw [U8.cast_Usize_val_eq] at filled
    exact plain.trans (filled.mono least)

/-- `Host.wrap` gives back as many octets as it was given. -/
theorem host_wrap_length (run : Host.wrap mem host now request out = ok (host', out')) : out'.length = out.length :=
  (host_wrap_keeps (n := 40 + request.options.len.val) run (by omega) fun _ _ => Nat.le_add_right ..).1

/-- `Ip.wrap` gives back as many octets as it was given. -/
theorem wrap_length
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.wrap mem ip now request out = ok (ip', out')) :
    out'.length = out.length :=
  let ⟨_, _, wrote⟩ := wrap_iff.mp run
  host_wrap_length wrote

/-- What IP was given behind the header it announced and the options in front is in the packet it wrote, at
the same place. -/
theorem wrap_keeps_body {next : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {head : fictionet_core.layer.Header (Frame U32)}
    (header : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.header mem ip request = ok (.Now head, next))
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.wrap mem ip now request out = ok (ip', out')) :
    out'.val.drop (head.len.val + request.options.len.val) = out.val.drop (head.len.val + request.options.len.val) := by
  obtain ⟨read, -⟩ := header_ready.mp header
  obtain ⟨_, _, wrote⟩ := wrap_iff.mp run
  exact (host_wrap_keeps wrote (Nat.add_le_add_right (header_least read) _) fun _ six =>
    (header_six read six).ge.trans (Nat.le_add_right ..)).2

#print axioms wrap_length
#print axioms wrap_keeps_body

end IpLayerTop
