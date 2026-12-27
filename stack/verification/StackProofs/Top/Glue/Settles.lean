import StackProofs.Top.Glue.PollUntold

/-! # Below the transports nothing ends

`Settles start s`: from `start` to `s` the clock of the stack stood, no lookup of Link ended, and IP picks the next hops it
picked. Whatever the stack does without telling the transports keeps it (`Untold.settles`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open LinkLayerTop
open StackEffect.Tx (linkMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {start a b : Stack R MB}

/-- What is the same in `s` as in `start`. -/
structure Settles (start s : Stack R MB) : Prop where
  link : LinkSettled s.last_now start.link s.link
  hops : HopsKept start.ip s.ip
  /-- So are the tests of the host's own addresses, and the default routers. -/
  six : s.ip.host.six = start.ip.host.six
  clock : s.last_now = start.last_now

theorem Untold.settles (untold : Untold a b) (held : Settles start a) : Settles start b where
  link := untold.settled held.link
  hops := held.hops.trans untold.ip
  six := untold.six.trans held.six
  clock := untold.clock.trans held.clock

/-- What waited for a lookup waits. -/
theorem Settles.later (held : Settles start a) : StaysLater start.link a.link := held.link.stays_later

/-- Link carries the families it carried. -/
theorem Settles.family (held : Settles start a) (address : addresses.Address) :
    fictionet_layer_link.Link.supports_family linkMem a.link address = fictionet_layer_link.Link.supports_family linkMem start.link address :=
  held.link.supports_family address

#print axioms Untold.settles
#print axioms Settles.later
#print axioms Settles.family

end StackGlue.Poll
