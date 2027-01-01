import TcpLayer.Top.Join.QueueSent
import TcpLayer.Top.Join.SettleSpec

/-! # A unit that TCP hands IP is a segment of its log

In a call where one unit crosses to IP and nothing else, a step of the call hands down a segment with the unit's
addresses and octets. IP refused nothing in it, so the step is no refusal for the length of the path. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerTopJoin

theorem given_of_unit {config : TcpHostConfig} {deviceMtu : U32} {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {log es : List TcpSettleEv} {h : List LayerEvSettle}
    {request : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading} {octets : List U8}
    (before : Kept (openResolutionFormWithSettle config deviceMtu key cookieKey) tcpReadingWithSettle log h)
    (after : Kept (openResolutionFormWithSettle config deviceMtu key cookieKey) tcpReadingWithSettle (log ++ es)
      (h ++ [.down (.unit request octets)])) :
    ∃ e ∈ project es, ¬ IsRefused e ∧
      (tcpToAddr request.source, tcpToAddr request.destination, tcpOcts octets) ∈ segmentsOf e.down := by
  obtain ⟨below, -, -, down⟩ := before.step after
  obtain ⟨d, _, read, -, made⟩ := List.forall₂_cons_left_iff.mp down
  obtain ⟨step, inside, gives⟩ := List.mem_flatMap.mp (made ▸ List.mem_cons_self (a := d))
  cases step with
  | base e =>
    refine ⟨e, List.mem_flatMap.mpr ⟨_, inside, List.mem_singleton_self e⟩, fun limited => ?_,
      List.mem_filterMap.mpr ⟨d, gives, ?_⟩⟩
    · cases e <;> cases limited <;>
      cases below ▸ List.mem_flatMap.mpr ⟨_, inside, List.mem_singleton_self _⟩
    · cases d with
      | reply => obtain ⟨rfl, rfl, -, -, -, -, rfl⟩ := read; rfl
      | conn _ _ x =>
        cases x with
        | segment => obtain ⟨rfl, rfl, -, -, -, -, -, -, -, rfl⟩ := read; rfl
        | negativeAdvice => cases read
  | _ => cases gives

#print axioms given_of_unit

end TcpLayerTopJoin
