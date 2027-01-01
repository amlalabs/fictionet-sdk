import IpLayer.Top.Admission.Arrive4
import IpLayer.Top.Routes.Tried

/-! # A reading of the host with its routes listed in the order it tries them

A host asks its routes only in that order, so the reading `inOrder` answers every question as the host's own does. Two
hosts that try the same routes in the same order therefore answer the same, wherever their default routes stand. -/

open Aeneas Aeneas.Std
open fictionet_layer_ip IpLayerHost

set_option autoImplicit false

namespace IpLayerTop.IpAdmissionView

variable (view : IpAdmissionView)

/-- The same host with its routes listed in the order tried. -/
def inOrder : IpAdmissionView :=
  { view with routes4 := view.tried4, routes6 := view.tried6, default4 := 0, default6 := 0 }

theorem tried4_inOrder : view.inOrder.tried4 = view.tried4 := triedOrder_again _ _

theorem takes4_inOrder : view.inOrder.takes4 = view.takes4 := by
  unfold takes4
  rw [tried4_inOrder]
  rfl

theorem nextHop4_inOrder : view.inOrder.nextHop4 = view.nextHop4 := by
  unfold nextHop4
  rw [tried4_inOrder, takes4_inOrder]
  rfl

theorem arrivesFor4_inOrder : view.inOrder.arrivesFor4 = view.arrivesFor4 := by
  unfold arrivesFor4 takenFrom4
  rw [takes4_inOrder]
  rfl

end IpLayerTop.IpAdmissionView
