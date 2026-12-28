import FictionetRouterCounted.interface_Port
import FictionetRouterCounted.interface_at_mut
import FictionetRouterCounted.interface_waiting
import FictionetRouterCounted.interface_Used_impl_device_mtu
import FictionetRouterCounted.interface_Used_mtu
import FictionetRouterCounted.interface_Used_next_poll
import CoreProofs.Lemmas.CountedBound

/-! # Work bounds for port accessors and metadata

Counted step bounds for `interface::at`, `interface::at_mut`,
`interface::waiting`, `Used::device_mtu`, `Used::mtu`, and `Used::next_poll`. -/

open Aeneas Aeneas.Std Result Counted fictionet_router

set_option autoImplicit false

namespace RouterProofs.Work.Interface

/-- Step bound for `interface::at`. -/
theorem at_work {D : Type _} (ports : Slice (interface.Port D)) (port : Usize) :
    Bounded (Counted.interface.at ports port) Counted.interface.at.cost :=
  Counted.interface.at.bounded ports port

/-- Step bound for `interface::at_mut`. -/
theorem at_mut_work {D : Type _} (ports : Slice (interface.Port D)) (port : Usize) :
    Bounded (Counted.interface.at_mut ports port) Counted.interface.at_mut.cost :=
  Counted.interface.at_mut.bounded ports port

/-- Step bound for `interface::waiting`. -/
theorem waiting_work {D : Type _} (ports : Slice (interface.Port D)) (port : Usize) :
    Bounded (Counted.interface.waiting ports port) Counted.interface.waiting.cost :=
  Counted.interface.waiting.bounded ports port

/-- Step bound for `Used::device_mtu`. -/
theorem device_mtu_work {D : Type _} (self : interface.Used D) :
    Bounded (Counted.interface.Used.impl.device_mtu self)
      Counted.interface.Used.impl.device_mtu.cost :=
  Counted.interface.Used.impl.device_mtu.bounded self

/-- Step bound for `Used::mtu`. -/
theorem mtu_work {D : Type _} (self : interface.Used D)
    (hop : fictionet_core.addresses.Address) :
    Bounded (Counted.interface.Used.mtu self hop) Counted.interface.Used.mtu.cost :=
  Counted.interface.Used.mtu.bounded self hop

/-- Step bound for `Used::next_poll`. -/
theorem next_poll_work {D : Type _} (self : interface.Used D) :
    Bounded (Counted.interface.Used.next_poll self) Counted.interface.Used.next_poll.cost :=
  Counted.interface.Used.next_poll.bounded self

end RouterProofs.Work.Interface
