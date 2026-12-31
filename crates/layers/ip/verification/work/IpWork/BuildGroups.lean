import IpWork.Loops.GroupReports
import FictionetLayerIpCounted.multicast_is_reportable_group4
import IpWork.ScanCalls
import FictionetLayerIpCounted.Host_join_group4
import FictionetLayerIpCounted.multicast_join_group4
import FictionetLayerIpCounted.Host_join_group6
import FictionetLayerIpCounted.multicast_is_reportable_group6
import FictionetLayerIpCounted.multicast_join_group6

/-! Building either group table takes at most one walk through its used
places. The caller supplies an upper bound on their number. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

counted_work Host.has_group4
counted_work Host.has_group6
counted_work multicast.join_group4
counted_work multicast.join_group6

variable {M : Type _} {A4 : Type _} {A6 : Type _} {R4 : Type _} {R6 : Type _}
  {Sl : Type _} {Re : Type _} {Ms : Type _} {Mb : Type _} {P4 : Type _} {P6 : Type _}

theorem Host.join_group4.work
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (self : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (group : U32) (n : Nat)
    (capacity : self.groups4_len.val ≤ n) :
    Bounded (Host.join_group4 mem self group)
      (80 + multicast.is_reportable_group4.cost + 2 * n) := by
  unfold Host.join_group4
  bound_done

theorem Host.join_group6.work
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (self : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (group : U128) (n : Nat)
    (capacity : self.groups6_len.val ≤ n) :
    Bounded (Host.join_group6 mem self group)
      (80 + multicast.is_reportable_group6.cost + 2 * n) := by
  unfold Host.join_group6
  bound_done

end fictionet_layer_ip.Counted
