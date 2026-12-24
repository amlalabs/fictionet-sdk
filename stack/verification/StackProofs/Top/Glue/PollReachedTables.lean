import StackProofs.Top.Glue.PollConfigureGiven
import StackProofs.Top.Glue.PollNativeUnifiedIpConfigure
import StackProofs.Top.Glue.PollNetTraceReached

/-! # What a configuration finds in the tables of a reached state

IP's record gives IP's bounds and the messages it owes. What Link's tables and IP's limits hold is asked for by
name. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerHost

set_option autoImplicit false

namespace StackGlue.Poll

theorem PublicLowerReached.tablesReady {p : PublicProfile} {s : p.Iface} {m : PublicModel p}
    (at_ : PublicLowerReached p s m) (called : LinkLayerTop.LinkCalled s.stack.link)
    (rows : s.stack.link.addresses_len.val ≤ 4) (distinct : (LinkAddress4.held4 s.stack.link).Nodup)
    (held : s.stack.link.broadcasts_len.val ≤ 4) (places : 4 ≤ s.stack.link.broadcasts_capacity.val)
    (four : room4 s.stack.ip = 4) : TablesReady s.stack :=
  have ⟨bounds, owed⟩ := ipNativeUnifiedRel_commitReadback at_.lower.ip
  { called, rows, distinct, held, places, bounds := bounds.toLiveBounds, four, owed }

#print axioms PublicLowerReached.tablesReady

end StackGlue.Poll
