import FictionetLayerLinkCounted.Link_up_capacity
import FictionetLayerLinkCounted.Link_owe_up
import LinkLayer.Inv.State.Memory
import FictionetLayerLinkCounted.Link_queue_up

/-! # Work of configured queue insertion -/

open Aeneas Aeneas.Std Result Counted
open LinkLayerState
set_option autoImplicit false

namespace fictionet_layer_link.Counted

theorem Link.up_capacity_configured_work (self : ArrayLink) :
    Bounded (Link.up_capacity Mem self) 2 := by
  unfold Link.up_capacity
  bound_done

theorem Link.queue_up_configured_work (self : ArrayLink) (item : OwedUp) (limit : Usize) :
    Bounded (Link.queue_up Mem self item limit) 4 := by
  unfold Link.queue_up
  have cap := Link.up_capacity_configured_work self
  bound_done

theorem Link.owe_up_configured_work (self : ArrayLink) (item : OwedUp) :
    Bounded (Link.owe_up Mem self item) 5 := by
  unfold Link.owe_up
  have queue := Link.queue_up_configured_work self item self.upward_notices
  bound_done

end fictionet_layer_link.Counted
