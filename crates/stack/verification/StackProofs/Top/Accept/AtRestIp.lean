import StackProofs.Top.Accept.AtRestLower
import StackProofs.Top.Control.PublicRecord

/-! # IP at rest

`PublicReached.ip_put_off`: in one run of IP's rules, the first message IP owes waits for its own next hop at every time
at which the stack is at rest, but for the last one that a `U64` holds, which stands for never.

NOT PROVED here: that no public call leaves IP `PutOffUnnamed`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll IpLayerTop

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile} {state : p.State} {m : PublicModel p}

/-- One run of IP's rules explains its record, and at every time of rest before the last, IP waits with the first message
this run owes for that message's next hop, or was told to wait and not for which hop. -/
theorem _root_.StackGlue.Poll.PublicReached.ip_put_off (reached : PublicReached p state m)
    (table : TcpTableReady p.tcp state.sockets.tcp) :
    ∃ st, AccountedLog m.base.ipCfg (ipEvolvedStart m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart) m.ipLog st ∧
      ∀ f more, st.q.owed = f :: more → ∀ t : U64, AtRest state t.val → t.val < U64.max →
        PutOff state.ifaceState.stack.ip t f.nextHop ∨ PutOffUnnamed state.ifaceState.stack.ip := by
  obtain ⟨st, run, waits⟩ := reached.controlled
  refine ⟨st, run, fun f more owed t rest early => ?_⟩
  obtain ⟨_, ip, -, -, wake, past⟩ := rest.lower_layers reached table
  exact waits f more t ip owed wake (show t.val < ip.val by omega)

end StackAccept
