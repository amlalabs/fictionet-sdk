import IpLayer.Lemmas.NativeOwedCheck
import IpLayer.Lemmas.Revalidate
import IpLayer.Top.Admission.Reads
import IpLayer.Top.Admission.Words4
import IpLayer.Top.Form.AdmissionView
import IpLayer.Top.Routes.Select4
import StackProofs.Top.Glue.PollEntryIpRevalidate6Static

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

/-- The native check of one IPv4 datagram that went to `old` is `recheck4`. -/
theorem _root_.IpLayerTop.IpAdmissionReads.packet4 {mem : Mem} {host : HostState} {view : IpAdmissionView}
    (reads : IpAdmissionReads mem host view) (packet : Slice U8) (clock : U64) (begun : Bool) {old : Std.Array U8 4#usize}
    (frame : StackBoundary.Frame) (bytes : wire packet.val = frame.bytes) (went : frame.nextHop = addrOf (.V4 old)) :
    ∃ chosen, nativeOwedPacketHop4 mem host packet begun (.V4 old) clock = ok chosen ∧
      chosen.map (fun hop => { frame with nextHop := addrOf hop }) = view.recheck4 clock begun frame := by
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
    have kept : Host.kept_hop4 mem host (.V4 old) header.destination = ok (if LinkBroadcastLegal
        (hostOf view.config view.addresses4 view.addresses6 [] []) (Whole.key4 frame.bytes) frame.nextHop then some (.V4 old) else none) := by
      obtain ⟨_, read, fits, same⟩ := reads.addresses4
      rw [same, went]
      exact kept_hop4_eq mem host read fits _ _ _ _ old header.destination rfl
        ((congrArg PathKey.destination (key4_words whole.1.1)).trans (by rw [← destination]))
    simp only [tested, bind_ok, decide_eq_true_eq, reads.next_hop4_run, ← hop, kept]
    by_cases admitted : view.admits4 frame.bytes
    · rw [ite_eq_left admitted, show view.recheck4 clock begun frame = _ from ite_eq_left ⟨whole.1, whole.2, admitted⟩]
      cases begun with
      | true => exact ⟨_, rfl, by simp only [↓reduceIte]; split <;> simp [← went]⟩
      | false =>
        cases chosen : view.hop4 clock frame.bytes with
        | none => exact ⟨none, by simp, by simp⟩
        | some next => exact ⟨some (.V4 (core.num.U32.to_be_bytes next)), by simp [(addrOf_v4 next).1], by simp [(addrOf_v4 next).2]⟩
    · rw [ite_eq_right admitted, show view.recheck4 clock begun frame = none from ite_eq_right fun h => admitted h.2.2]
      exact ⟨none, rfl, rfl⟩

/-- `checks` for the IPv6 family, from the part of the reading it uses. -/
theorem _root_.IpLayerTop.IpAdmissionReads6.checks {mem : Mem} {host : HostState} {view : IpAdmissionView}
    (reads : IpAdmissionReads6 mem host view) (clock : U64) :
    NativeOwedCheckReads mem .V6 clock (view.recheck .V6 clock) host := by
  convert recheck6_reads reads.sends6_run fun destination => reads.next_hop6_run destination clock using 1
  funext begun frame
  simp only [IpAdmissionView.recheck, IpAdmissionView.recheck6, IpAdmissionView.admits6, IpAdmissionView.hop6, wireSource6,
    wireDestination6]
  grind

/-- For each family and at any clock, the native recheck of a frame is `IpAdmissionView.recheck` of it. -/
theorem _root_.IpLayerTop.IpAdmissionReads.checks {mem : Mem} {host : HostState} {view : IpAdmissionView}
    (reads : IpAdmissionReads mem host view) (family : reasm.Version) (clock : U64) :
    NativeOwedCheckReads mem family clock (view.recheck family clock) host := by
  cases family with
  | V6 => exact reads.six.checks clock
  | V4 =>
    intro begun hop packet
    rw [nativeOwedFrameDecision_frame]
    cases hop with
    | V6 octets => exact ⟨_, rfl, (ite_eq_right (by simp [addrOf])).symm⟩
    | V4 octets =>
      obtain ⟨chosen, run, same⟩ := reads.packet4 packet clock begun ⟨addrOf (.V4 octets), wire packet.val, 0⟩ rfl rfl
      exact ⟨chosen, congrArg some run, same.trans (ite_eq_left (by simp [addrOf])).symm⟩

end StackGlue.Poll
