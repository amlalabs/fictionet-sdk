import LinkLayer.Top.Clone
import NetProofs.Acceptance.NewMemory
import NetProofs.Lemmas.Calls.HeapCalls
import StackProofs.Effect.Stack.LinkLayer

/-! # `link_memory`: the memory of a new network's link on a heap

The one place its body is opened. -/

open Aeneas Aeneas.Std Result fictionet_stack
open LinkClone (copies_of_spec)
open NetAccept
open SameVec (same same_val thenOk)
open _root_.Link.Calls (LinkMemory)

set_option autoImplicit false

namespace NetCalls

universe u

variable {A : Type} {H : Type u} {heap : fictionet_net.iface.heap.Heap H A} {log : H → List Event}

/-- The octets of a link's blocks. -/
noncomputable def linkCost (A : Type) (neighbours notices : Usize) : ℕ∞ :=
  costOf fictionet_layer_link.Neighbour A neighbours + costOf fictionet_layer_link.nd.Neighbour6 A neighbours +
    costOf fictionet_layer_link.OwedUp A notices + costOf (Std.Array fictionet_layer_link.nd.Own 4#usize) A 1#usize +
    costOf (Std.Array fictionet_layer_link.nd.Dest6 8#usize) A 1#usize +
    costOf (Std.Array fictionet_layer_link.Owed 8#usize) A 1#usize

/-- `Arenas::on` puts the tables in arenas, and changes none. -/
private theorem on_tables (four six up own destinations owed) : ∃ arenas : HeapLink,
    fictionet_layer_link.memory.ArenasMArrayU324Clause0_NeighboursClause0_OwnClause0_Neighbours6ArrayRouter62Clause0_Destinations6Clause0_OwedClause0_OwedUp.on
      LinkMemory.owned.mem four six up own destinations owed = ok arenas ∧ arenas.neighbours = four ∧
      arenas.neighbours6 = six ∧ arenas.owed_up = up ∧ arenas.own = own ∧ arenas.destinations6 = destinations ∧
      arenas.owed = owed := by
  unfold fictionet_layer_link.memory.ArenasMArrayU324Clause0_NeighboursClause0_OwnClause0_Neighbours6ArrayRouter62Clause0_Destinations6Clause0_OwedClause0_OwedUp.on
  exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **`link_memory`**: new arenas for a link, which own every block granted; or none, when one was refused and the others
went back. -/
theorem link_memory_gives (keeps : Keeps heap log) {limits : NetLimits} {need : fictionet_net.net.limits.Layout}
    (neighbours : need.neighbors.val = neighboursFor limits) (notices : need.link_notices.val = noticesFor limits)
    (start : H) : Gives heap log start (linkCost A need.neighbors need.link_notices)
      (fictionet_net.iface.owned.link_memory heap start need) (NewLinkMemory limits) := by
  unfold fictionet_net.iface.owned.link_memory
  rw [← LinkMemory.owned_is_translated A]
  refine (places_gives keeps .neighbour (copies_of_spec LinkLayerState.nb_clone_eq) start _ _).next (fun _ => rfl) ?_
  rintro _ h rfl held
  refine .join keeps held (places_gives keeps .neighbour6 (copies_of_spec LinkLayerState.nb6_clone_eq) h _ _) (fun _ => rfl) ?_
  rintro _ h rfl held
  refine .join keeps held (places_gives keeps .notice (copies_of_spec LinkLayerState.up_clone_eq) h _ _) (fun _ => rfl) ?_
  rintro _ h rfl held
  refine .boxed .ownAddresses keeps held three_blocks (fun _ => rfl) fun held three => ?_
  refine .boxed .destinations6 keeps held three (fun _ => rfl) fun held three => ?_
  refine .boxed .owedFrames keeps held three (fun _ => rfl) fun held _ => ?_
  obtain ⟨arenas, on, four, six, up, own, destinations, owed⟩ :=
    on_tables (same fictionet_layer_link.NO_NEIGHBOUR need.neighbors) (same fictionet_layer_link.nd.NO_NEIGHBOUR6 need.neighbors)
      (same fictionet_layer_link.NOTHING_UP need.link_notices) _ _ _
  refine .done (thenOk on rfl) ⟨?_, ?_, ?_, own, destinations, owed, ?_⟩ (held.as ?_)
  · rw [four, same_val, neighbours]
  · rw [six, same_val, neighbours]
  · rw [up, same_val, notices]
  · rwa [four, six, up, own, destinations, owed]
  · rintro _ ⟨_, ⟨_, ⟨_, ⟨_, _, ⟨_, _, a, b, rfl⟩, c, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    exact .link (four ▸ a) (six ▸ b) (up ▸ c)

/-- A link has room on such arenas, when there are more places for neighbours than for default routers. -/
theorem new_link_memory_room {limits : NetLimits} {arenas : HeapLink} (new : NewLinkMemory limits arenas)
    (enough : fictionet_layer_link.nd.ROUTERS6.val < neighboursFor limits) : StackEffect.LinkRoom arenas := by
  have four : arenas.neighbours.val.length = neighboursFor limits :=
    (congrArg List.length new.neighbours).trans List.length_replicate
  have six : arenas.neighbours6.val.length = neighboursFor limits :=
    (congrArg List.length new.neighbours6).trans List.length_replicate
  have up : arenas.owed_up.val.length = noticesFor limits :=
    (congrArg List.length new.notices).trans List.length_replicate
  refine ⟨by omega, by omega, ?_⟩
  rw [four, six, up, LinkEffect.default_config_eq, noticesFor, LinkEffect.owed_up_eq]
  simp only
  scalar_tac

end NetCalls
