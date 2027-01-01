import IpLayer.Top.Admission.Reads
import IpLayer.Top.Routed.Inv

/-! # The checks of a Redirect make it one that IP may hold -/

open Aeneas Aeneas.Std
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

/-- A Redirect whose source the host sends from, whose gateway is no broadcast address, whose path is off the link and
in whose router's place the routes put it is as `RoutedRedirect` asks. -/
theorem RoutedRedirect.of_view {view : IpAdmissionView} {source destination gateway router : U32} {clock : U64}
    (sends : view.sends4 source = true) (narrow : bcastHop4 view.addresses4 gateway = false)
    (routed : staticOrDefault4 view.config view.addresses4 (selectRoute4 view.tried4 destination clock) = some router)
    (off : (view.takes4 source && takenDirect4 view.addresses4 source destination ||
      direct4 (hostOf view.config view.addresses4 ⟨[], [], []⟩ [] []) (natBytes 4 source.val)
        (natBytes 4 destination.val)) = false) :
    RoutedRedirect view.config view.addresses4 view.tried4 source destination gateway router where
  remote := (Bool.or_eq_false_iff.mp off).2
  far := by
    unfold IpAdmissionView.sends4 IpAdmissionView.holds4 at sends
    unfold takenDirect4 at off ⊢
    grind
  default := fun none => by rw [none] at routed; exact routed
  gateway := narrow
  router := staticOrDefault4_narrow routed

end IpLayerTop
