import CoreProofs.Lemmas.CountedLength
import FictionetLayerIp.Groups.Ip_Insts_Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal_emit
import IpLayer.Top.Multicast.WriteIgmpPacket
import IpLayer.Top.Multicast.WriteMldPacket
import Ipv4WriteFrag
import Ipv6Write
import Library

/-! # `emit` leaves the length of the buffer it writes into

This holds of every `emit` that returns, whatever state IP is in. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

private theorem header4_length {out after : Slice U8} {header : fictionet_proto_ip.ipv4.Outgoing} {more flag : Bool}
    {offset : U16} (ran : fictionet_proto_ip.ipv4.write_fragment out header more offset = ok (flag, after)) :
    after.length = out.length := by
  obtain ⟨r, run, post⟩ := Ipv4Write.ok_of_spec (Ipv4WriteFrag.ipv4_fragment_write out header more offset)
  cases Library.ok_inj (ran.symm.trans run)
  cases flag with
  | true => exact post.2.2.2.2.2.1
  | false => exact congrArg Slice.length post.1

private theorem header6_length {out after : Slice U8} {header : fictionet_proto_ip.ipv6.Outgoing} {flag : Bool}
    (ran : fictionet_proto_ip.ipv6.write out header = ok (flag, after)) : after.length = out.length := by
  by_cases fits : 40 ≤ out.length ∧ out.length - 40 ≤ 65535 ∧ header.flow_label.val < 2 ^ 20
  · obtain ⟨r, run, -, same, -⟩ := Ipv4Write.ok_of_spec (Ipv6Write.ipv6_write_ok out header fits.1 fits.2.1 fits.2.2)
    cases Library.ok_inj (ran.symm.trans run)
    exact same
  · obtain ⟨r, run, same⟩ := Ipv4Write.ok_of_spec (Ipv6Write.ipv6_write_false out header fits)
    cases Library.ok_inj (ran.symm.trans run)
    exact congrArg (fun r : Bool × Slice U8 => r.2.length) same

private theorem fragment_length {m : icmp.Message} {whole out after : Slice U8}
    (ran : icmp.write_fragment m whole out = ok after) : after.length = out.length := by
  unfold icmp.write_fragment at ran
  obtain ⟨⟨_, _, _⟩, _, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨_, _⟩, opened, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  have back := (Counted.len_index_mut_range_from opened).2
  iterate 6 obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  split at ran
  · obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    split at ran
    · cases Library.ok_inj ran; exact back _
    · obtain ⟨⟨_, _⟩, wrote, ran⟩ := Library.bind_ok_inv ran
      simp only [Std.uncurry_apply_pair] at ran
      obtain ⟨⟨_, _⟩, reopened, ran⟩ := Library.bind_ok_inv ran
      simp only [Std.uncurry_apply_pair] at ran
      iterate 3 obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
      cases Library.ok_inj ran
      exact ((Counted.len_index_mut_range reopened).2.2 _).trans ((header6_length wrote).trans (back _))
  · obtain ⟨⟨_, _⟩, wrote, ran⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj ran
    exact (header4_length wrote).trans (back _)

private theorem pop_into_length {q q' : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {out after : Slice U8}
    (ran : icmp.Icmp.pop_into mem q out = ok (q', after)) : after.length = out.length := by
  unfold icmp.Icmp.pop_into at ran
  split at ran
  · exact congrArg Slice.length (Library.ok_pair_inj ran).2.symm
  · iterate 3 obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, wrote, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    cases (Library.ok_pair_inj ran).2
    split at wrote
    · split at wrote <;> obtain ⟨_, _, wrote⟩ := Library.bind_ok_inv wrote
      · exact (Counted.len_copy_from_slice wrote).1
      · exact fragment_length wrote
    · exact congrArg Slice.length (Library.ok_inj wrote).symm

private theorem igmp_length {source group : U32} {kind : igmp.Kind} (notQuery : kind ≠ .Query) {out after : Slice U8} {n}
    (ran : multicast.write_igmp_packet source kind group out = ok (n, after)) : after.length = out.length := by
  obtain ⟨_, run, post⟩ := IpLayerMulticast.write_igmp_packet_spec source kind notQuery group out
  cases Library.ok_inj (ran.symm.trans run)
  cases n with
  | none => exact congrArg Slice.length post.1
  | some => exact post.2.2.2.length_eq

private theorem mld_length {source group : U128} {kind : mld.RecordType} {out after : Slice U8} {n}
    (ran : multicast.write_mld_report_packet source group kind out = ok (n, after)) : after.length = out.length := by
  obtain ⟨_, run, post⟩ := IpLayerMulticast.write_mld_report_packet_spec source group kind out
  cases Library.ok_inj (ran.symm.trans run)
  cases n with
  | none => exact congrArg Slice.length post.1
  | some => exact post.2.2.2.2.length_eq

private theorem report_length {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {report : reports.GroupReport}
    {out after : Slice U8} (ran : Host.write_report mem host report out = ok after) : after.length = out.length := by
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  cases report
  case Join4 | Leave4 =>
    obtain ⟨⟨_, _⟩, wrote, ran⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj ran; exact igmp_length (by simp) wrote
  all_goals
    obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨⟨_, _⟩, wrote, ran⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj ran; exact mld_length wrote

theorem emit_length {ip after : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64} {out written : Slice U8}
    (ran : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.emit mem ip now out = ok (after, written)) :
    written.length = out.length := by
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.emit at ran
  obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨first, _, ran⟩ := Library.bind_ok_inv ran
  cases first with
  | none =>
    iterate 2 obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨⟨_, _⟩, popped, ran⟩ := Library.bind_ok_inv ran
    cases (Library.ok_pair_inj ran).2
    exact pop_into_length popped
  | some =>
    obtain ⟨_, wrote, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    cases (Library.ok_pair_inj ran).2
    exact report_length wrote

#print axioms emit_length

end IpLayerTop
