import IpLayer.Top.Runs.Owed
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
        (∃ gateway, selectRoute4 view.tried4 source view.stored = some gateway ∧
          view.holds4 gateway = true) ∧ bcast4 view.addresses4 source = false) := by
  simp only [sends4, takes4, Bool.or_eq_true, Bool.and_eq_true, Option.any_eq_true, and_assoc,
    Bool.not_eq_true']

open IpLayerTop.IpAdmissionView in
theorem _root_.IpLayerTop.IpAdmissionView.sends6_iff (view : IpAdmissionView) (source : U128) :
    view.sends6 source = true ↔ view.holds6 source = true ∨
      (view.config.any_ip = true ∧ unicastSource6 source = true ∧
        ∃ gateway, selectRoute6 view.tried6 source view.stored = some gateway ∧
          view.holds6 gateway = true) := by
  simp only [sends6, Bool.or_eq_true, Bool.and_eq_true, Option.any_eq_true, and_assoc]

/-- A kept message has the octets and the Type of Service it had. -/
theorem _root_.IpLayerTop.IpAdmissionView.recheckBoth_keeps {view : IpAdmissionView} {clock : U64} {begun : Bool}
    {frame kept : StackBoundary.Frame} (run : view.recheckBoth clock begun frame = some kept) :
    kept.bytes = frame.bytes ∧ kept.tos = frame.tos :=
  Prod.mk.inj (recheckBoth_owedWire run)

#print axioms IpAdmissionView.sends4_iff
#print axioms IpAdmissionView.sends6_iff
#print axioms IpAdmissionView.recheckBoth_keeps

end StackGlue.Poll
