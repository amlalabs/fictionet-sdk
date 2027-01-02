import IpLayer.Top.RoutesRest
import StackProofs.Top.Accept.AtRest
import StackProofs.Top.Accept.LinkStand
import StackProofs.Top.Accept.WakeLeast
import StackProofs.Top.Glue.PollRoutesClock

/-! # Link and IP at rest

`LowerAtRest state t`: the wake of Link and that of IP is never or past the millisecond `t`, and the stack's clock is not past
`t`. A stack at rest has that (`AtRest.lower`), and one whose poll ended at the most packets it has to send inside the host. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerTop LinkLayerTop
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackAcceptJoin

variable {p : PublicProfile} {state : p.State} {m : PublicModel p} {t : Nat}

/-- The wake of the layers below the transports is never or past `t` milliseconds, and the stack's clock is not past `t`. -/
structure LowerAtRest (state : p.State) (t : Nat) : Prop where
  clock : state.ifaceState.stack.last_now.val ≤ t
  past : ∀ wake, Stack.lower_wake p.link.mem p.ip.mem state.ifaceState.stack = ok wake → wake.val = U64.max ∨ t < wake.val

/-- At such a rest, the wake of Link and the wake of IP are each never or past `t`. -/
theorem LowerAtRest.layers (rest : LowerAtRest state t) (reached : PublicReached p state m) :
    ∃ link ip, p.link.takes.LayerInst.wake state.ifaceState.stack.link = ok link ∧
      (link.val = U64.max ∨ t < link.val) ∧
      (StackDriven.Prepare.ipTakes p.ip).LayerInst.wake state.ifaceState.stack.ip = ok ip ∧
      (ip.val = U64.max ∨ t < ip.val) := by
  obtain ⟨link, linkRun, -⟩ := reached.link_wake_before
  obtain ⟨ip, ipRun, -⟩ := reached.ip_wake_before
  obtain ⟨_, wake, -, -, run, least⟩ := reached.lower_wake linkRun ipRun
  have past := rest.past wake run
  have linkTop : link.val ≤ U64.max := by scalar_tac
  have ipTop : ip.val ≤ U64.max := by scalar_tac
  have some_ : 0 < U64.max := by scalar_tac
  split at least <;> [omega; exact ⟨link, ip, linkRun, by omega, ipRun, by omega⟩]

/-- Nor does IP owe the host itself a message. -/
theorem LowerAtRest.none_inside (rest : LowerAtRest state t) (reached : PublicReached p state m) :
    tx.Stack.first_owed_inside p.link.mem p.ip.mem state.ifaceState.stack = ok state.ifaceState.stack.ip.host.icmp.len := by
  obtain ⟨_, linkRun, -⟩ := reached.link_wake_before
  obtain ⟨_, ipRun, -⟩ := reached.ip_wake_before
  obtain ⟨place, wake, first, most, run, least⟩ := reached.lower_wake linkRun ipRun
  have past := rest.past wake run
  have some_ : 0 < U64.max := by scalar_tac
  split at least
  · omega
  · exact (UScalar.eq_of_val_eq (by scalar_tac) : place = state.ifaceState.stack.ip.host.icmp.len) ▸ first

theorem AtRest.lower (rest : AtRest state t) (reached : PublicReached p state m)
    (table : TcpTableReady p.tcp state.sockets.tcp) : LowerAtRest state t := by
  obtain ⟨_, selected, -, -⟩ := reached.wake_in_time table
  obtain ⟨_, _, _, run, past, -⟩ := rest.layers selected
  exact ⟨rest.clock, fun _ also => Library.ok_inj (run.symm.trans also) ▸ past⟩

/-- **At rest** neither the time of Link's next request nor that of a route comes before the rest. -/
theorem AtRest.lower_waits {u : U64} (rest : AtRest state u.val) (reached : PublicReached p state m)
    (table : TcpTableReady p.tcp state.sockets.tcp) (link : LinkStand state m) (small : u.val < U64.max) :
    u.val < state.ifaceState.stack.link.arp_due.val ∧ RoutesRest (ipMem p.ip) state.ifaceState.stack.ip u := by
  obtain ⟨_, _, due, linkPast, ip, ipPast⟩ := (rest.lower reached table).layers reached
  obtain ⟨-, -, timer, -⟩ := link_quiet (by rw [link.called.never_deferred]; exact nofun) due
    (linkPast.elim (small.trans_eq ·.symm) id)
  exact ⟨timer, .of_wake ip (ipPast.elim (small.trans_eq ·.symm) id)⟩

/-- So IP reads its routes as at the clock of the stack. -/
theorem AtRest.routes_now {u : U64} (rest : AtRest state u.val) (reached : PublicReached p state m)
    (table : TcpTableReady p.tcp state.sockets.tcp) (link : LinkStand state m) (small : u.val < U64.max) :
    IpRoutesNow state.ifaceState.stack :=
  ⟨rest.clock.trans_lt small, (rest.lower_waits reached table link small).2.at_ reached.lower.ready.ipClock rest.clock⟩

#print axioms AtRest.lower_waits

end StackAccept
