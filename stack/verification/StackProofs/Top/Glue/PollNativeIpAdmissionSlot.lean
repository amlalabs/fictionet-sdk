import IpLayer.Lemmas.NativeOwedCheck
import Ipv6Write
import IpLayer.Top.Admission.Reads
import StackProofs.Top.Glue.PollNativeIpAdmissionView

/-! The native check of one occupied slot is the check of the host's reading, in
both families and with `any_ip` on or off. -/

open Aeneas Aeneas.Std Result
open fictionet_core.addresses (Address)
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReroute IpLayerDropTo IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

local notation "HostState" => Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6
local notation "Mem" => memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6

theorem word4_of {word : U32} {value : Nat} (same : word.val = value) :
    (⟨BitVec.ofNat 32 value⟩ : U32) = word := by
  subst same
  apply UScalar.eq_of_val_eq
  change (BitVec.ofNat _ word.bv.toNat).toNat = word.bv.toNat
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt word.bv.isLt

/-- The native check of one IPv4 datagram is `recheck4`. -/
theorem _root_.IpLayerTop.IpAdmissionReads.packet4 {mem : Mem} {host : HostState} {view : IpAdmissionView}
    (reads : IpAdmissionReads mem host view) (packet : Slice U8) (clock : U64)
    (frame : StackBoundary.Frame) (bytes : wire packet.val = frame.bytes) :
    ∃ chosen, nativeOwedPacketHop4 mem host packet clock = ok chosen ∧
      chosen.map (fun hop => { frame with nextHop := addrOf hop }) = view.recheck4 clock frame := by
  obtain ⟨decoded, parse, meaning⟩ := ok_of_spec (taken_spec packet)
  unfold nativeOwedPacketHop4
  rw [parse, bind_ok]
  cases decoded with
  | none =>
    refine ⟨none, rfl, ?_⟩
    have refused : ¬ (WellFormed4 frame.bytes ∧ Clean4 frame.bytes ∧ view.admits4 frame.bytes) := by
      rw [← bytes]; exact fun h => meaning ⟨h.1, h.2.1⟩
    rw [IpAdmissionView.recheck4, ite_eq_right refused]; rfl
  | some header =>
    have post : TakenPost packet header := meaning
    have source : wireSource4 frame.bytes = header.source := by
      rw [← bytes]; exact word4_of post.source_eq
    have destination : wireDestination4 frame.bytes = header.destination := by
      rw [← bytes]; exact word4_of post.destination_eq
    have tos : wireTos4 frame.bytes = header.tos := by
      rw [← bytes, wireTos4, ← post.tos_eq]
      apply UScalar.eq_of_val_eq
      change (BitVec.ofNat _ header.tos.bv.toNat).toNat = header.tos.bv.toNat
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt header.tos.bv.isLt
    have protocol : v4Protocol frame.bytes = 2 ↔ header.protocol = igmp.PROTOCOL := by
      rw [← bytes, ← post.protocol_eq, igmp.PROTOCOL]
      exact ⟨fun h => UScalar.eq_of_val_eq h, fun h => by rw [h]; rfl⟩
    have whole : WellFormed4 frame.bytes ∧ Clean4 frame.bytes := by
      rw [← bytes]; exact ⟨post.well_formed, post.clean⟩
    have admits : view.admits4 frame.bytes ↔
        (header.source = 0#u32 ∧ header.protocol = igmp.PROTOCOL) ∨ view.sends4 header.source = true := by
      rw [IpAdmissionView.admits4, source, protocol]
    have hop : view.hop4 clock frame.bytes =
        view.nextHop4 clock header.source header.destination header.tos := by
      rw [IpAdmissionView.hop4, source, destination, tos]
    have tested : (if header.source = 0#u32 ∧ header.protocol = igmp.PROTOCOL then ok true
        else Host.sends_from4 mem host header.source) = ok (decide (view.admits4 frame.bytes)) := by
      rw [reads.sends4_run]
      split
      · rename_i unspecified
        rw [decide_eq_true (admits.mpr (.inl unspecified))]
      · rename_i specified
        refine congrArg ok (Bool.eq_iff_iff.mpr ?_)
        rw [decide_eq_true_iff, admits]
        exact ⟨.inr, fun h => h.resolve_left specified⟩
    simp only [tested, bind_ok, decide_eq_true_eq, reads.next_hop4_run, ← hop]
    by_cases admitted : view.admits4 frame.bytes
    · have kept : view.recheck4 clock frame = (view.hop4 clock frame.bytes).map fun hop =>
          { frame with nextHop := natBytes 4 hop.val } := ite_eq_left ⟨whole.1, whole.2, admitted⟩
      rw [kept, ite_eq_left admitted]
      cases view.hop4 clock frame.bytes with
      | none => exact ⟨none, rfl, rfl⟩
      | some next =>
        refine ⟨some (.V4 (core.num.U32.to_be_bytes next)), ?_, ?_⟩
        · simp only [(addrOf_v4 next).1, bind_ok]
        · simp only [Option.map_some, (addrOf_v4 next).2]
    · have dropped : view.recheck4 clock frame = none := ite_eq_right fun h => admitted h.2.2
      rw [dropped, ite_eq_right admitted]
      exact ⟨none, rfl, rfl⟩

private theorem word6_of {word : U128} {value : Nat} (same : word.val = value) :
    (⟨BitVec.ofNat 128 value⟩ : U128) = word := by
  subst same
  apply UScalar.eq_of_val_eq
  change (BitVec.ofNat _ word.bv.toNat).toNat = word.bv.toNat
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt word.bv.isLt

/-- The fixed header native reads is there for forty octets of version 6, and names
the packet's source and destination. -/
private theorem fixed_reading (packet : Slice U8) :
    ∃ decoded, fictionet_proto_ip.ipv6.fixed packet = ok decoded ∧
      (decoded.isSome ↔ 40 ≤ (wire packet.val).length ∧ v6Version (wire packet.val) = 6) ∧
      ∀ header, decoded = some header → wireSource6 (wire packet.val) = header.source ∧
        wireDestination6 (wire packet.val) = header.destination := by
  obtain ⟨decoded, run, meaning⟩ := ok_of_spec
    (Ipv6Write.ipv6_fixed_read ⟨fun _ => false, fun _ => false, fun _ => 0⟩ packet)
  refine ⟨decoded, run, ?_⟩
  cases decoded with
  | none =>
    refine ⟨⟨fun h => (Bool.false_ne_true h).elim, fun h => ?_⟩, fun _ h => nomatch h⟩
    rcases meaning with short | version
    · exact absurd h.1 (Nat.not_le.mpr short.1)
    · exact absurd h.2 version.2.2
  | some header =>
    obtain ⟨long, version, _, _, _, source, destination⟩ := meaning
    refine ⟨⟨fun _ => ⟨long, version⟩, fun _ => rfl⟩, fun _ h => ?_⟩
    cases h
    exact ⟨word6_of source, word6_of destination⟩

/-- The native check of one IPv6 packet is `recheck6`. -/
theorem _root_.IpLayerTop.IpAdmissionReads6.packet6 {mem : Mem} {host : HostState} {view : IpAdmissionView}
    (reads : IpAdmissionReads6 mem host view) (packet : Slice U8) (clock : U64)
    (frame : StackBoundary.Frame) (bytes : wire packet.val = frame.bytes) :
    ∃ chosen, nativeOwedPacketHop6 mem host packet clock = ok chosen ∧
      chosen.map (fun hop => { frame with nextHop := addrOf hop }) = view.recheck6 clock frame := by
  obtain ⟨decoded, parse, shape, names⟩ := fixed_reading packet
  rw [bytes] at shape names
  unfold nativeOwedPacketHop6
  rw [parse, bind_ok]
  cases decoded with
  | none =>
    refine ⟨none, rfl, ?_⟩
    rw [IpAdmissionView.recheck6, ite_eq_right fun h => by simpa using shape.mpr ⟨h.1, h.2.1⟩]; rfl
  | some header =>
    have whole := shape.mp rfl
    obtain ⟨source, destination⟩ := names header rfl
    have admits : view.admits6 frame.bytes ↔
        (header.source = 0#u128 ∧ header.destination = mld.ALL_MLDV2_ROUTERS) ∨
          view.sends6 header.source = true := by
      rw [IpAdmissionView.admits6, source, destination]
    have tested : (if header.source = 0#u128 ∧ header.destination = mld.ALL_MLDV2_ROUTERS then ok true
        else Host.sends_from6 mem host header.source) = ok (decide (view.admits6 frame.bytes)) := by
      rw [reads.sends6_run]
      split
      · rename_i unspecified
        rw [decide_eq_true (admits.mpr (.inl unspecified))]
      · rename_i specified
        refine congrArg ok (Bool.eq_iff_iff.mpr ?_)
        rw [decide_eq_true_iff, admits]
        exact ⟨.inr, fun h => h.resolve_left specified⟩
    simp only [tested, bind_ok, decide_eq_true_eq, reads.next_hop6_run]
    by_cases admitted : view.admits6 frame.bytes
    · have kept : view.recheck6 clock frame = (view.hop6 clock frame.bytes).map fun hop =>
          { frame with nextHop := natBytes 16 hop.val } := ite_eq_left ⟨whole.1, whole.2, admitted⟩
      rw [kept, ite_eq_left admitted, IpAdmissionView.hop6, destination]
      refine ⟨_, rfl, ?_⟩
      rw [Option.map_map]
      exact congrArg (Option.map · _) (funext fun next => by
        simp only [Function.comp_apply, (addrOf_v6 next).2])
    · have dropped : view.recheck6 clock frame = none := ite_eq_right fun h => admitted h.2.2
      rw [dropped, ite_eq_right admitted]
      exact ⟨none, rfl, rfl⟩

theorem _root_.IpLayerTop.IpAdmissionReads.packet6 {mem : Mem} {host : HostState} {view : IpAdmissionView}
    (reads : IpAdmissionReads mem host view) (packet : Slice U8) (clock : U64)
    (frame : StackBoundary.Frame) (bytes : wire packet.val = frame.bytes) :
    ∃ chosen, nativeOwedPacketHop6 mem host packet clock = ok chosen ∧
      chosen.map (fun hop => { frame with nextHop := addrOf hop }) = view.recheck6 clock frame :=
  reads.six.packet6 packet clock frame bytes

/-- `checks` for the IPv6 family, from the part of the reading it uses. -/
theorem _root_.IpLayerTop.IpAdmissionReads6.checks {mem : Mem} {host : HostState} {view : IpAdmissionView}
    (reads : IpAdmissionReads6 mem host view) (clock : U64) :
    NativeOwedCheckReads mem .V6 clock (view.recheck .V6 clock) host := by
  intro other same ms bs slot message hms hbs room bytes arena active stored fits
  obtain ⟨packet, octets, run⟩ := native_revalidated_owed_slot_read mem other .V6 clock ms bs
    hms hbs room bytes arena slot active message stored fits
  have here : IpAdmissionReads6 mem other view := by
    rw [same]; exact ⟨reads.config, reads.stored, reads.addresses6, reads.routes6⟩
  rw [run]
  have frameHop : (frameAt message bs other.icmp.size.val slot.val).nextHop = addrOf message.hop := rfl
  cases old : message.hop with
  | V4 hop =>
    have short : (frameAt message bs other.icmp.size.val slot.val).nextHop.length = 4 := by
      rw [frameHop, old]; simp [addrOf, wire_length]
    exact ⟨_, rfl, by rw [← old]; exact (ite_eq_left short).symm⟩
  | V6 hop =>
    have long : (frameAt message bs other.icmp.size.val slot.val).nextHop.length ≠ 4 := by
      rw [frameHop, old]; simp [addrOf, wire_length]
    obtain ⟨chosen, ran, same⟩ := here.packet6 packet clock _ octets
    exact ⟨chosen, ran, same.trans (ite_eq_right long).symm⟩

/-- At every occupied slot, for each family and at any clock, the literal
`revalidated_owed_hop` is `IpAdmissionView.recheck` of the frame in that slot. -/
theorem _root_.IpLayerTop.IpAdmissionReads.checks {mem : Mem} {host : HostState} {view : IpAdmissionView}
    (reads : IpAdmissionReads mem host view) (family : reasm.Version) (clock : U64) :
    NativeOwedCheckReads mem family clock (view.recheck family clock) host := by
  cases family with
  | V6 => exact reads.six.checks clock
  | V4 =>
    intro other same ms bs slot message hms hbs room bytes arena active stored fits
    obtain ⟨packet, octets, run⟩ := native_revalidated_owed_slot_read mem other .V4 clock ms bs
      hms hbs room bytes arena slot active message stored fits
    have here : IpAdmissionReads mem other view := by rw [same]; exact reads.ring other.icmp
    rw [run]
    have frameHop : (frameAt message bs other.icmp.size.val slot.val).nextHop = addrOf message.hop := rfl
    cases old : message.hop with
    | V4 hop =>
      have short : (frameAt message bs other.icmp.size.val slot.val).nextHop.length = 4 := by
        rw [frameHop, old]; simp [addrOf, wire_length]
      obtain ⟨chosen, ran, same⟩ := here.packet4 packet clock _ octets
      exact ⟨chosen, ran, same.trans (ite_eq_left short).symm⟩
    | V6 hop =>
      have long : (frameAt message bs other.icmp.size.val slot.val).nextHop.length ≠ 4 := by
        rw [frameHop, old]; simp [addrOf, wire_length]
      exact ⟨_, rfl, by rw [← old]; exact (ite_eq_right long).symm⟩

#print axioms IpAdmissionReads.packet4
#print axioms IpAdmissionReads.packet6
#print axioms IpAdmissionReads.checks

end StackGlue.Poll
