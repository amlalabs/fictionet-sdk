import StackProofs.Top.Glue.PollNetTraceReached

/-! # At a reached state UDP has left no record alone

The items of UDP's ordinary run in the model's log hold no `.offered`: the UDP table's own relation
carries it (`PublicUdpKept.tookAll`), and every step that adds items keeps it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

theorem PublicReached.udpTookAll {p : PublicProfile} {state : p.State} {m : PublicModel p}
    (reached : PublicReached p state m) : allTaken m.udp.log.model = true := by
  obtain ⟨_, _, st, _⟩ := reached.udp.aligned
  exact st.kept.tookAll

#print axioms PublicReached.udpTookAll

end StackGlue.Poll
