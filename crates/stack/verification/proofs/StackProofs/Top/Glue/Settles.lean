import LinkLayer.Top.CalledTables
import StackProofs.Top.Glue.PollNetTraceLinkStage
import StackProofs.Top.Glue.PollPublicLinkPrepared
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

variable {im : IpMemory} {p : PublicProfile} {i : p.Iface} {m : PublicModel p}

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

/-- Where Link's clock is the stack's, an Ethernet link that public calls reach is in order. -/
private theorem reached_ethernet (reached : PublicLowerReached p i m)
    (now_ : i.stack.last_now.val ≤ i.stack.link.now.val) (medium : i.stack.link.medium = .Ethernet) :
    EthernetAt i.stack.link := by
  obtain ⟨target, staged⟩ := reached.lower.staged reached.unlimited_ready reached.maxTime
  have early := staged.targetTime
  rw [(callTime_eq_val_of_le_max_instant reached.maxTime).2.1] at early
  have related : LinkRelated m.base (unlimitedStack i.stack).link := ⟨_, _, m.base.linkClock.to_rel staged.link
    ((LinkReceiveLimit.limited_now ..).trans (UScalar.eq_of_val_eq (Nat.le_antisymm
      (by simpa only [LinkReceiveLimit.limited_now] using m.base.linkClock.clock_le staged.link) (early.trans now_))))⟩
  exact .of_limited (related.ethernet (related.medium.symm.trans ((LinkLayerTop.limited_medium ..).trans medium)))

/-- **Where Link has nothing to do** and owes IP nothing, what follows can be measured. -/
theorem Settles.start (lower : PublicLowerReached p i m)
    (none_ : LinkLayerForm.NoneDue i.stack.link i.stack.last_now) (owes : i.stack.link.owed_up_len.val = 0) :
    Settles i.stack i.stack := by
  have room : 2 < i.stack.link.upward_notices.val := by rw [lower.called.notices_val]; decide
  have reached := (Nat.min_le_left i.stack.last_now.val (U64.max - 1)).trans none_.1
  refine ⟨?_, .refl _, rfl, rfl⟩
  cases medium : i.stack.link.medium with
  | Ip => exact .of_bare (lower.bare_link medium).quiet medium lower.called room reached owes
  | Ethernet => exact .of_start (reached_ethernet lower none_.1 medium) lower.called.ready.1 room reached none_.idle owes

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
