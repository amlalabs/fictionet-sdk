import LinkLayer.Inv.State.Memory

/-! # IP is told of a failed lookup before the next one starts

`LookupsTold`: IP is owed no failure of an IPv4 address whose lookup is open. Neighbor Discovery owes IP failures of
IPv6 addresses only, so none of its steps changes `failures4`, the IPv4 failures owed. -/

open Aeneas Aeneas.Std fictionet_layer_link
open _root_.Link.Calls (Up NdState pushOwedUp)

set_option autoImplicit false

namespace LinkLayerState

/-- IP is owed no failure of an address whose lookup is open. -/
def LookupsTold (rows : List Neighbour) (owed : List Up) : Prop :=
  ∀ n ∈ rows, LinkEffect.isPending n.kept → ∀ silent, Up.unreachable (bytes4 n.address) silent ∉ owed

/-- The IPv4 addresses whose failed lookup IP is still owed. -/
def failures4 (owed : List Up) : List _root_.Link.Bytes :=
  owed.filterMap fun
    | .unreachable hop _ => if hop.length = 4 then some hop else none
    | _ => none

theorem mem_failures4 {owed : List Up} (address : U32) :
    bytes4 address ∈ failures4 owed ↔ ∃ silent, .unreachable (bytes4 address) silent ∈ owed := by
  unfold failures4
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨u, here, eq⟩
    split at eq
    · split at eq <;> cases eq
      exact ⟨_, here⟩
    · cases eq
  · exact fun ⟨_, here⟩ => ⟨_, here, by simp [bytes4_length]⟩

theorem failures4_append (owed more : List Up) : failures4 (owed ++ more) = failures4 owed ++ failures4 more :=
  List.filterMap_append

theorem failures4_push (cap : Option Nat) (owed : List Up) {more : List Up} (none_ : failures4 more = []) :
    failures4 (pushOwedUp cap owed more) = failures4 owed := by
  unfold pushOwedUp
  split
  · rfl
  · rw [failures4_append, none_, List.append_nil]

/-- An IPv6 address is no IPv4 address. -/
theorem failures4_unreachable6 (a : _root_.Link.Nd.Ip6) (silent : Bool) :
    failures4 [.unreachable a.toList silent] = [] := by
  simp [failures4]

theorem failures4_reports (reports : List StackBoundary.AddressReport) : failures4 (reports.map .report) = [] := by
  simp [failures4]

theorem failures4_act (n : NdState) (a : _root_.Link.Nd.Ip6) (actions : List _root_.Link.Nd.Host.Action)
    (cap : Option Nat) : failures4 (n.act a actions cap).owedUp = failures4 n.owedUp := by
  refine failures4_push _ _ ?_
  split
  · exact failures4_unreachable6 a true
  · rfl

theorem failures4_tell (n : NdState) (cap : Option Nat) (router : Option _root_.Link.Nd.Ip6) :
    failures4 (n.tell cap router).owedUp = failures4 n.owedUp := by
  unfold NdState.tell
  split
  · rfl
  · exact (failures4_append ..).trans (List.append_nil _)

variable {rows : List Neighbour} {owed owed' : List Up}

theorem LookupsTold.of_failures4 (told : LookupsTold rows owed) (same : failures4 owed' = failures4 owed) :
    LookupsTold rows owed' := fun n member pending => by
  rw [← not_exists, ← mem_failures4, same, mem_failures4, not_exists]
  exact told n member pending

theorem LookupsTold.tail {u : Up} (told : LookupsTold rows (u :: owed)) : LookupsTold rows owed :=
  fun n member pending silent here => told n member pending silent (List.mem_cons_of_mem u here)

theorem LookupsTold.set (told : LookupsTold rows owed) {place : Nat} {row : Neighbour}
    (new : LinkEffect.isPending row.kept → ∀ silent, Up.unreachable (bytes4 row.address) silent ∉ owed) :
    LookupsTold (rows.set place row) owed := fun n member pending => by
  rcases List.mem_or_eq_of_mem_set member with old | rfl
  · exact told n old pending
  · exact new pending

end LinkLayerState
