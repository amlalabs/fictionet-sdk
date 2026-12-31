import StackProofs.Top.Accept.StationsTransportFrame
import StackProofs.Top.Glue.PollNetTraceReached

/-! # A stack with no settings left to apply has those of the program -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

/-- **At an interface that calls lead to, with no settings left to apply (`clear`), IP and Link have the settings the
program gave.** -/
theorem _root_.StackGlue.Poll.PublicLowerReached.hasSettings {p : PublicProfile} {face : p.Iface} {m : PublicModel p}
    (reached : PublicLowerReached p face m) (clear : face.changed = false) :
    HasSettings face.stack (heldBy face.cx.asked false) face.cx.given_routes.list := by
  have held := reached.held
  have addresses := held.addrs4
  have gateway := congrArg Prod.fst held.gateways
  have broadcasts := held.link.broadcasts
  have rows := (InstalledRoutesFrom.requested reached.installed (congrArg Prod.snd reached.table_limits)).1
  rw [← held.addressing_of_clear clear] at addresses gateway broadcasts rows
  have table := Library.ok_inj ((IpGiven.given_routes_routing_spec _ _).symm.trans face.cx.asked_routed)
  exact {
    held := by rw [addresses]; rfl
    sizes := addresses ▸ fun e there => Nat.le_of_not_lt fun long => held.context.valid e there (.inl long)
    valid := addresses ▸ fun e there =>
      Nat.lt_of_not_le fun group => held.context.valid e there (.inr (.inr (.inr (.inl group))))
    broadcasts := fun a => by
      have alone : Function.Injective fun a : U32 => a.bv := fun ⟨_⟩ ⟨_⟩ same => congrArg _ same
      rw [addresses, ← List.mem_map_of_injective alone, broadcasts]
      simp [directedOf, eq_comm, and_assoc]
    few := (List.length_take_le' _ _).trans (by simp)
    routes := ⟨_, rows.trans (congrArg rowsOf table.symm), gateway.trans (congrArg (·.gateway4) table.symm)⟩ }

#print axioms PublicLowerReached.hasSettings

end StackAccept
