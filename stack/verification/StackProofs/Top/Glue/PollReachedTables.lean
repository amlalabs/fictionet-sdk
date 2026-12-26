import LinkLayer.Top.CalledTables
import LinkLayer.Top.Constants
import StackProofs.Top.Glue.PollAppliedHeldQuiet
import StackProofs.Top.Glue.PollNativeUnifiedIpConfigure

/-! # What a configuration finds in the tables of a reached state

Link's table has the addresses last applied, each once. IP's record gives IP's bounds and the messages it owes. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerHost

set_option autoImplicit false

namespace StackGlue.Poll

theorem PublicLowerReached.tablesReady {p : PublicProfile} {s : p.Iface} {m : PublicModel p}
    (at_ : PublicLowerReached p s m) : TablesReady s.stack :=
  have ⟨bounds, owed⟩ := ipNativeUnifiedRel_commitReadback at_.lower.ip
  have ⟨capacity, held⟩ := at_.called.places
  { called := at_.called, rows := at_.link_addresses_few, held := held.trans (Nat.min_le_right _ _)
    places := (capacity.trans LinkConstants.default_addresses).ge
    distinct := at_.held.link.distinct
    bounds := bounds.toLiveBounds
    four := congrArg (min 4 ·.1.1.val) at_.table_limits
    owed }

#print axioms PublicLowerReached.tablesReady

end StackGlue.Poll
