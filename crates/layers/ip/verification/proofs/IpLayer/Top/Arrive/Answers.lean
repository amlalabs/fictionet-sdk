import IpLayer.Lemmas.Arrive.WholeAnswer
import IpLayer.Top.Rfc.NoticeAddress

/-! # What IP answers about an arriving packet

A packet that is no fragment is answered at once (`WholeAnswer`): a datagram handed up is the start of that very packet. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerV4 IpLayerMoves
open FictionetSpec.Ip
set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- What IP answers about `packet`: `WholeAnswer`, or what it answers about a fragment. -/
def PacketAnswer (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (packet : fictionet_interface_packets.IpInput (Slice U8)) (out : fictionet_core.layer.Arrival
      (fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8))) fictionet_interface_packets.Taken ×
      Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop :=
  match packet with
  | .Ipv4 p _ => WholeAnswer p.val out.1 ∨ v4MF (wire p.val) = true ∨ v4FragmentOffset (wire p.val) ≠ 0
  | .Ipv6 p _ => WholeAnswer p.val out.1 ∨ FragmentAnswer mem .V6 out
  | .Failure _ => out.1 = .Done

private theorem taken_fragment {p : Slice U8} {h : fictionet_proto_ip.ipv4.Header}
    (taken : v4.taken_ingress p = ok (some h)) (part : v4.is_fragment h = ok true) :
    v4MF (wire p.val) = true ∨ v4FragmentOffset (wire p.val) ≠ 0 := by
  obtain ⟨_, ran, read⟩ := Library.ok_of_spec (taken_ingress_spec p)
  cases Library.ok_inj (taken.symm.trans ran)
  rw [← read.1.more_fragments_eq, ← read.1.fragment_offset_eq]
  unfold v4.is_fragment at part
  rcases Bool.or_eq_true_iff.mp (Library.ok_inj part) with more | offset
  · exact .inl more
  · exact .inr fun zero => bne_iff_ne.mp offset (UScalar.eq_of_val_eq zero)

theorem arrive_answers {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (laws : MemLaws mem)
    {ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64} {packet : fictionet_interface_packets.IpInput (Slice U8)} {out}
    (ran : Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused.arrive
      mem ip now (.Packet packet) = ok out) : PacketAnswer mem packet out := by
  unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused.arrive at ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  cases packet with
  | Ipv4 p link =>
    obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    exact (v4_arrive_answers ran).imp_right fun ⟨_, taken, part⟩ => taken_fragment taken part
  | Ipv6 p group =>
    obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    exact (v6_arrive_answers ran).imp_right fun ⟨_, _, ran⟩ => (v6_gather_moves laws ran).2
  | Failure => cases Library.ok_inj ran; rfl

end IpLayerTop
