import StackProofs.Top.Glue.PollNativeIpAdmissionCompletedKept
import StackProofs.Top.Glue.PollNativeIpAdmissionCompletedTable
import IpLayer.Lemmas.V6.Field.DecodeFragmentProps

/-! An IPv6 datagram that a fragment completes goes where the fragment goes. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerReassemble IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {ip middle : StackEffect.StackIp R MB}

/-- A datagram that the IPv6 fragment `packet` completes goes where the fragment goes. -/
def CompletedNamed6 (ip : StackEffect.StackIp R MB) (now : U64) (packet : Slice U8) : Prop :=
  ∀ host clock link header at_ middle slot,
    fictionet_core.layer.call_time now = ok clock →
    (if (ip.host.routes6_len != 0#usize) = true then Host.set_now (ipMem R MB) ip.host clock else ok ip.host) =
      ok host →
    fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes
      packet = ok (.Ok header) →
    header.tail = .Fragment at_ → Completes6 { ip with host := host } middle clock link packet header at_ slot →
    WholeNamed6 middle slot header.destination

theorem Completes6.named (named : ReasmNamed6 ip) {now : U64} {link : fictionet_interface_packets.LinkCast}
    {packet : Slice U8} {header : fictionet_proto_ip.ipv6.Packet} {at_ slot : Usize}
    (parse : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes
      packet = ok (.Ok header)) (tail : header.tail = .Fragment at_)
    (completes : Completes6 ip middle now link packet header at_ slot) :
    WholeNamed6 middle slot header.destination := by
  obtain ⟨_, expired, opened, placed, ended, marked, kept, _, _, _, _, _, _, _, _, _, _, ⟨some, short, fits⟩, stopping, _,
    ⟨expiring, opening⟩, found, placing, ending, _, marking, keeping, completing, rfl⟩ := completes
  have read := decode_fragment_props ip.host.config [] [] [] [] packet header at_ parse tail
  have inPacket : at_.val ≤ packet.length := by have := read.header_fits; have := read.end_le; omega
  obtain ⟨named, room⟩ := named.expire_key expiring
  rw [← room] at fits
  obtain ⟨named, room⟩ := named.slot_for (by rfl) (by rfl) (by omega) opening found
  rw [← room] at fits
  obtain ⟨named, _⟩ := named.placed some fits stopping placing ending
  have long : 40 ≤ (wire packet.val).length := by
    rw [wire_length]; have := read.at_ge_40; change 40 ≤ packet.length; omega
  have goes : destination6 (wire packet.val) = natBytes 16 header.destination.val := by
    obtain ⟨_, run, post⟩ := ok_of_spec (Ipv6Walk.ipv6_packet_decode packet)
    cases Library.ok_inj (run.symm.trans parse)
    obtain ⟨_, _, _, _, _, goes⟩ := post
    exact (IpLayerWireFacts.destination6_natBytes _ long _ goes).symm
  exact (named.marked marking).kept read.at_ge_40 short inPacket (read.field_pos.imp id (·.1)) goes keeping |>.whole
    (ip := { expired with host := { expired.host with now := _ }, reasm := kept }) completing

theorem completedNamed6 (named : ReasmNamed6 ip) (now : U64) (packet : Slice U8) : CompletedNamed6 ip now packet :=
  fun host _ _ _ _ _ _ _ _ parse tail completes =>
    Completes6.named (ip := { ip with host := host }) named parse tail completes

#print axioms completedNamed6

end StackGlue.Poll
