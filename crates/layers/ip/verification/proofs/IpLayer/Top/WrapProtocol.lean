import IpLayer.Effect.Ip.Wrap
import FictionetLayerIp.Groups.Ip_Insts_Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal_wrap
import IpLayer.Effect.Host.HeaderFor
import IpLayer.Effect.Host.Hop6For
import IpLayer.Effect.Host.Route6For
import IpLayer.Lemmas.WireMut
import IpLayer.Lemmas.Options4.Written
import Ipv4Write
import Ipv6Write

/-! # An IPv4 packet that `wrap` writes names the protocol it was asked for

This holds of every `wrap` that returns, whatever state IP is in, when IP was ready to send the unit
and the packet has room for its header and no more octets than IPv4 can count. -/

open Aeneas Aeneas.Std Result fictionet_core.addresses
open fictionet_layer_ip fictionet_interface_datagrams IpLayerWire FictionetSpec.Ip

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

/-- IP is ready to send only between two addresses of one family, and options only over IPv4. -/
theorem ready_same_family {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {request : IpSend U32 fictionet_interface_datagrams.Leading} {head}
    (ready : Host.header_for mem host request = ok (.Now head)) :
    (∃ s d, request.source = .V4 s ∧ request.destination = .V4 d) ∨
      ∃ s d, request.source = .V6 s ∧ request.destination = .V6 d ∧ request.options.len = 0#u8 := by
  cases (IpEffect.header_for_effect mem _ _ _).mp ready with
  | unspecified d s | held d s | anyIp d s => exact .inl ⟨_, _, s, d⟩
  | v6 d hop _ =>
    cases (IpEffect.hop6_for_effect mem _ _ _ _).mp hop with
    | noHop route | fits route => cases (IpEffect.route6_for_effect mem _ _ _ _).mp route with
      | checked s plain => exact .inr ⟨_, _, s, d, not_not.mp (not_or.mp plain).1⟩
  | v6Refused d hop =>
    cases (IpEffect.hop6_for_effect mem _ _ _ _).mp hop with
    | refused route => cases (IpEffect.route6_for_effect mem _ _ _ _).mp route with
      | checked s plain => exact .inr ⟨_, _, s, d, not_not.mp (not_or.mp plain).1⟩

private theorem four_named {options : Leading} {now : U64} {out plain after : Slice U8} {header : fictionet_proto_ip.ipv4.Outgoing} {flag : Bool}
    (least : 20 ≤ out.length) (most : out.length ≤ 65535)
    (ran : fictionet_proto_ip.ipv4.write out header = ok (flag, plain))
    (took : IpLayerTop.withOptions options plain now = ok after) : byteAt (wire after.val) 9 = header.protocol.val := by
  obtain ⟨⟨_, _⟩, run, rfl, _⟩ := Ipv4Write.ok_of_spec (Ipv4Write.write_spec out header least most)
  cases Result.ok_injective (ran.symm.trans run)
  obtain ⟨-, d, encodes, -, protocol, -⟩ := IpLayerOptions.withOptions_encodes ran least most took
  obtain ⟨-, -, -, -, -, _, -, rfl⟩ := Witness.meaning_parts encodes.2.2.2.2
  exact (Nat.mod_eq_of_lt (Witness.byteAt_lt _ 9)).symm.trans protocol

private theorem six_written {out after : Slice U8} {header : fictionet_proto_ip.ipv6.Outgoing} {flag : Bool}
    (least : 40 ≤ out.length) (most : out.length ≤ 65575) (label : header.flow_label = 0#u32)
    (ran : fictionet_proto_ip.ipv6.write out header = ok (flag, after)) :
    byteAt (wire after.val) 0 / 16 = 6 := by
  have flow : header.flow_label.val = 0 := by rw [label]; rfl
  obtain ⟨_, run, _, _, whole⟩ :=
    Ipv4Write.ok_of_spec (Ipv6Write.ipv6_write_ok out header least (by omega) (by omega))
  cases Result.ok_injective (ran.symm.trans run)
  dsimp only at whole
  have class_ : header.traffic_class.val < 256 := by scalar_tac
  simp [whole, Wire.beBytes, Wire.byte_val, byteAt, wire, flow]
  omega

theorem wrap_names_protocol {ip after : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64} {request : IpSend U32 fictionet_interface_datagrams.Leading}
    {out written : Slice U8} {head} (ready : Host.header_for mem ip.host request = ok (.Now head))
    (fits : match request.destination with
      | .V4 _ => 20 ≤ out.length ∧ out.length ≤ 65535
      | .V6 _ => 40 ≤ out.length ∧ out.length ≤ 65575)
    (ran : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.wrap mem ip now request out =
      ok (after, written)) (four : byteAt (wire written.val) 0 / 16 = 4) :
    byteAt (wire written.val) 9 = request.protocol.val := by
  replace ran := IpLayerTop.wrap_iff.mp ran
  obtain ⟨_, rfl, ran⟩ := ran
  obtain ⟨plain, ran, took⟩ := IpEffect.host_wrap_effect.mp ran
  unfold Host.wrap_bare at ran
  iterate 2 obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
  rcases ready_same_family ready with ⟨_, _, source, destination⟩ | ⟨_, _, source, destination, bare⟩ <;>
    simp only [Std.uncurry_apply_pair, source, destination] at ran fits
  · iterate 4 obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨⟨_, _⟩, wrote, ran⟩ := Library.bind_ok_inv ran
    cases (Library.ok_pair_inj ran).2
    exact four_named fits.1 fits.2 wrote took
  · obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    unfold wrap6 at ran
    iterate 2 obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨⟨_, _, _, _⟩, _, ran⟩ := Library.bind_ok_inv ran
    simp only [Std.uncurry_apply_pair] at ran
    obtain ⟨⟨_, _⟩, wrote, ran⟩ := Library.bind_ok_inv ran
    cases (Library.ok_pair_inj ran).2
    cases Library.ok_inj ((ite_eq_left bare).symm.trans took)
    rw [six_written fits.1 fits.2 rfl wrote] at four
    cases four

#print axioms wrap_names_protocol

end IpLayerTop
