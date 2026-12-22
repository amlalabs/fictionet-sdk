import StackProofs.Top.Glue.PollNativeIpAdmissionPass

/-! What it means that a check keeps an owed message: its source is held, or taken in
under `any_ip` by a live route and no broadcast address of the host, or it is a group report from the unspecified address;
its next hop is the one the host's routes give at that clock; its octets stay. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

open IpLayerTop.IpAdmissionView in
/-- The route `selectRoute4` picks is the longest live prefix, at the stored clock. -/
theorem _root_.IpLayerTop.IpAdmissionView.sends4_iff (view : IpAdmissionView) (source : U32) :
    view.sends4 source = true ↔ view.holds4 source = true ∨
      (view.config.any_ip = true ∧ unicastSource4 source = true ∧
        (∃ gateway, selectRoute4 view.routes4 source view.stored = some gateway ∧
          view.holds4 gateway = true) ∧ bcastHop4 view.addresses4 source = false) := by
  simp only [sends4, takes4, Bool.or_eq_true, Bool.and_eq_true, Option.any_eq_true, and_assoc,
    Bool.not_eq_true']

open IpLayerTop.IpAdmissionView in
theorem _root_.IpLayerTop.IpAdmissionView.sends6_iff (view : IpAdmissionView) (source : U128) :
    view.sends6 source = true ↔ view.holds6 source = true ∨
      (view.config.any_ip = true ∧ unicastSource6 source = true ∧
        ∃ gateway, selectRoute6 view.routes6 source view.stored = some gateway ∧
          view.holds6 gateway = true) := by
  simp only [sends6, Bool.or_eq_true, Bool.and_eq_true, Option.any_eq_true, and_assoc]

open IpLayerTop.IpAdmissionView in
theorem _root_.IpLayerTop.IpAdmissionView.recheck4_iff (view : IpAdmissionView) (clock : U64)
    (frame kept : StackBoundary.Frame) :
    view.recheck4 clock frame = some kept ↔
      WellFormed4 frame.bytes ∧ Clean4 frame.bytes ∧ view.admits4 frame.bytes ∧
      ∃ hop, view.hop4 clock frame.bytes = some hop ∧
        kept = { frame with nextHop := natBytes 4 hop.val } := by
  unfold recheck4
  split
  · rename_i whole
    rw [Option.map_eq_some_iff]
    exact ⟨fun ⟨hop, routed, same⟩ => ⟨whole.1, whole.2.1, whole.2.2, hop, routed, same.symm⟩,
      fun ⟨_, _, _, hop, routed, same⟩ => ⟨hop, routed, same.symm⟩⟩
  · rename_i broken
    exact ⟨fun h => (nomatch h), fun h => (broken ⟨h.1, h.2.1, h.2.2.1⟩).elim⟩

open IpLayerTop.IpAdmissionView in
theorem _root_.IpLayerTop.IpAdmissionView.recheck6_iff (view : IpAdmissionView) (clock : U64)
    (frame kept : StackBoundary.Frame) :
    view.recheck6 clock frame = some kept ↔
      40 ≤ frame.bytes.length ∧ v6Version frame.bytes = 6 ∧ view.admits6 frame.bytes ∧
      ∃ hop, view.hop6 clock frame.bytes = some hop ∧
        kept = { frame with nextHop := natBytes 16 hop.val } := by
  unfold recheck6
  split
  · rename_i whole
    rw [Option.map_eq_some_iff]
    exact ⟨fun ⟨hop, routed, same⟩ => ⟨whole.1, whole.2.1, whole.2.2, hop, routed, same.symm⟩,
      fun ⟨_, _, _, hop, routed, same⟩ => ⟨hop, routed, same.symm⟩⟩
  · rename_i broken
    exact ⟨fun h => (nomatch h), fun h => (broken ⟨h.1, h.2.1, h.2.2.1⟩).elim⟩

open IpLayerTop.IpAdmissionView in
/-- A kept message has the octets and the Type of Service it had. -/
theorem _root_.IpLayerTop.IpAdmissionView.recheckBoth_keeps {view : IpAdmissionView} {clock : U64}
    {frame kept : StackBoundary.Frame} (run : view.recheckBoth clock frame = some kept) :
    kept.bytes = frame.bytes ∧ kept.tos = frame.tos := by
  unfold recheckBoth at run
  split at run
  · obtain ⟨_, _, _, _, _, rfl⟩ := (view.recheck4_iff clock frame kept).mp run
    exact ⟨rfl, rfl⟩
  · obtain ⟨_, _, _, _, _, rfl⟩ := (view.recheck6_iff clock frame kept).mp run
    exact ⟨rfl, rfl⟩

#print axioms IpAdmissionView.sends4_iff
#print axioms IpAdmissionView.sends6_iff
#print axioms IpAdmissionView.recheck4_iff
#print axioms IpAdmissionView.recheck6_iff
#print axioms IpAdmissionView.recheckBoth_keeps

end StackGlue.Poll
