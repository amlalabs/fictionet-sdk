import StackProofs.Top.Accept.AtRest
import StackProofs.Top.Accept.WakeLeast

/-! # Link and IP at rest

`AtRest.lower_layers`: in a stack at rest at `t`, the wake of Link and the wake of IP are never or past `t`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackAcceptJoin

variable {p : PublicProfile} {state : p.State} {m : PublicModel p} {t : Nat}

theorem AtRest.lower_layers (rest : AtRest state t) (reached : PublicReached p state m)
    (table : TcpTableReady p.tcp state.sockets.tcp) :
    ∃ link ip, StackHeadlineJoin.linkTakes.LayerInst.wake state.ifaceState.stack.link = ok link ∧
      (link.val = U64.max ∨ t < link.val) ∧
      (StackDriven.Prepare.ipTakes p.R p.MB).LayerInst.wake state.ifaceState.stack.ip = ok ip ∧
      (ip.val = U64.max ∨ t < ip.val) := by
  obtain ⟨wake, selected, -, -⟩ := reached.wake_in_time table
  obtain ⟨link, linkRun, -⟩ := reached.link_wake_before
  obtain ⟨ip, ipRun, -⟩ := reached.ip_wake_before
  have least := selected_le_lower selected linkRun ipRun
  have past := rest.past wake selected
  have linkTop : link.val ≤ U64.max := by scalar_tac
  have ipTop : ip.val ≤ U64.max := by scalar_tac
  exact ⟨link, ip, linkRun, by omega, ipRun, by omega⟩

end StackAccept
