import StackProofs.Top.Glue.PollUntold

/-! # Below the transports nothing ends

`Settles start s`: from `start` to `s` the clock of the stack stood, no lookup of Link ended, and IP picks the next hops it
picked. Whatever the stack does without telling the transports keeps it (`Untold.settles`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open LinkLayerTop

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}

/-- What is the same in `s` as in `start`. -/
structure Settles (start s : stackOn! lm im) : Prop where
  link : LinkSettled s.last_now start.link s.link
  hops : HopsKept start.ip s.ip
  /-- So are the tests of the host's own addresses, and the default routers. -/
  six : s.ip.host.six = start.ip.host.six
  clock : s.last_now = start.last_now

theorem Untold.settles {start a b : stackOn! lm im} (untold : Untold a b) (held : Settles start a) : Settles start b where
  link := untold.settled held.link
  hops := held.hops.trans untold.ip
  six := untold.six.trans held.six
  clock := untold.clock.trans held.clock

/-- **Where Link is settled** what follows can be measured. -/
theorem Settles.start {s : stackOn! lm im} (settled : LinkSettled s.last_now s.link s.link) : Settles s s :=
  ⟨settled, .refl _, rfl, rfl⟩

variable {start a : stackOn! lm im}

/-- What waited for a lookup waits. -/
theorem Settles.later (held : Settles start a) : StaysLater start.link a.link := held.link.stays_later

/-- Link carries the families it carried. -/
theorem Settles.family (held : Settles start a) (address : addresses.Address) :
    fictionet_layer_link.Link.supports_family lm.mem a.link address = fictionet_layer_link.Link.supports_family lm.mem start.link address :=
  held.link.supports_family address

/-- Link is on the same medium. -/
theorem Settles.medium (held : Settles start a) : a.link.medium = start.link.medium :=
  congrArg (fun parts => parts.2.1) held.link.host.held

#print axioms Untold.settles
#print axioms Settles.start
#print axioms Settles.later
#print axioms Settles.family
#print axioms Settles.medium

end StackGlue.Poll
