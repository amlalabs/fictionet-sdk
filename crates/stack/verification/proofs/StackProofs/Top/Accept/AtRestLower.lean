import StackProofs.Top.Accept.AtRest
import StackProofs.Top.Accept.FinalStands
import StackProofs.Top.Accept.WakeLeast

/-! # Link and IP at rest

`LowerAtRest state t`: the wake of Link and that of IP is never or past the millisecond `t`, and the stack's clock is not past
`t`. A stack at rest has that (`Stood.lower`), and one whose poll ended at the most packets it has to send inside the host. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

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

theorem Stood.lower {o : Offsets} {s : Settings} {n : Nat} {g : Program} {r : Records} (stood : Stood o s n state m g r)
    (rest : AtRest state t) : LowerAtRest state t :=
  rest.lower stood.with_.reached stood.with_.table.ready

end StackAccept
