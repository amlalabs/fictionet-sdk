import RfcFormTcpHost.Facts1
import TcpLayer.Lemmas.Data.AgreedIndep
import TcpLayer.Lemmas.Handshake.Host.Log.WireCloseOrigin

/-! # What a cookie's rules read of the records

A cookie's `<SYN,ACK>` and its confirmation read the ports the host keeps (`kept`), the busy listener
the cookie answers for (`firstKeeper`) and that listener's Diffserv field (`listenerDiffservAt`). All
three read a record only through the events of its current connection, whatever was agreed there. -/

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopHandshakeHostLog (totalOwn current_append_left current_append_right)

set_option autoImplicit false

namespace TcpLayerCookie

variable {Message : Type} {cs cs' : Nat → List (Inc Message)} {pre : List (HostEv Message)}

/-- The current connection of every record named has the same events in both readings. -/
def KeptAlike (cs cs' : Nat → List (Inc Message)) (pre : List (HostEv Message)) : Prop :=
  ∀ n ∈ names pre, (current (cs n) (subLog n pre).length).map Prod.snd =
    (current (cs' n) (subLog n pre).length).map Prod.snd

theorem KeptAlike.symm (same : KeptAlike cs cs' pre) : KeptAlike cs' cs pre :=
  fun n named => (same n named).symm

/-- Records whose current connections read the same are alike. -/
theorem KeptAlike.of_current
    (same : ∀ n ∈ names pre, (current (cs n) (subLog n pre).length).map (fun p => (p.1.agreed, p.1.pair, p.2)) =
      (current (cs' n) (subLog n pre).length).map (fun p => (p.1.agreed, p.1.pair, p.2))) :
    KeptAlike cs cs' pre := fun n named => by
  simpa only [Option.map_map, Function.comp_def] using congrArg (Option.map fun p => p.2.2) (same n named)

/-- So are those that differ only in the last connection of one record, when it has the same events
so far. -/
theorem KeptAlike.of_last {nm : Nat} {init : List (Inc Message)} {last last' : Inc Message}
    (here : cs nm = init ++ [last]) (here' : cs' nm = init ++ [last']) (others : ∀ n, n ≠ nm → cs' n = cs n)
    (carried : last'.carried = last.carried)
    (own : last'.own.take ((subLog nm pre).length - totalOwn init) =
      last.own.take ((subLog nm pre).length - totalOwn init)) :
    KeptAlike cs cs' pre := fun n _ => by
  by_cases same : n = nm
  · subst same
    rw [here, here']
    by_cases early : (subLog n pre).length < totalOwn init
    · rw [current_append_left _ _ early, current_append_left _ _ early]
    · rw [current_append_right _ _ (by simp) (Nat.le_of_not_lt early),
        current_append_right _ _ (by simp) (Nat.le_of_not_lt early)]
      simp only [current, Option.map_some, carried, own]
  · rw [others n same]

/-- Neither record has a current connection, or both have one, with the same events. -/
private theorem KeptAlike.at_name (same : KeptAlike cs cs' pre) {n : Nat} (named : n ∈ names pre) :
    (current (cs n) (subLog n pre).length = none ∧ current (cs' n) (subLog n pre).length = none) ∨
      ∃ c c' log, current (cs n) (subLog n pre).length = some (c, log) ∧
        current (cs' n) (subLog n pre).length = some (c', log) := by
  have events := same n named
  generalize current (cs n) (subLog n pre).length = one at events ⊢
  generalize current (cs' n) (subLog n pre).length = other at events ⊢
  cases one <;> cases other
  · exact .inl ⟨rfl, rfl⟩
  · cases events
  · cases events
  · exact .inr ⟨_, _, _, rfl, congrArg (fun log => some (_, log)) (Option.some.inj events).symm⟩

theorem KeptAlike.keptAt (same : KeptAlike cs cs' pre) {n : Nat} (named : n ∈ names pre) :
    keptAt cs pre n = keptAt cs' pre n := by
  unfold HostForm.keptAt
  obtain ⟨one, other⟩ | ⟨c, c', _, one, other⟩ := same.at_name named
  · rw [one, other]
  · cases awaitsAt n pre <;> simp only [one, other, TcpLayerTopDataAgreedIndep.phase_agreed_indep c.agreed c'.agreed]

theorem KeptAlike.kept (same : KeptAlike cs cs' pre) : kept cs pre = kept cs' pre :=
  List.flatMap_congr fun _ named => same.keptAt (List.mem_eraseDups.mp named)

private theorem KeptAlike.keepers (same : KeptAlike cs cs' pre) (pair : Lookup.Pair AddressesRoutes.Address) :
    keepers cs pre pair = keepers cs' pre pair :=
  List.filter_congr fun _ named => by rw [same.keptAt (List.mem_eraseDups.mp named)]

private theorem named_of_mem_keepers {pair : Lookup.Pair AddressesRoutes.Address} {n : Nat}
    (keeps : n ∈ HostForm.keepers cs pre pair) : n ∈ names pre :=
  List.mem_eraseDups.mp (List.mem_filter.mp keeps).1

/-- The busy listener a cookie answers for is that of a record named. -/
theorem named_of_firstKeeper {pair : Lookup.Pair AddressesRoutes.Address} {n : Nat}
    (first : firstKeeper cs pre pair = some n) : n ∈ names pre := by
  rcases Option.or_eq_some_iff.mp first with bound | ⟨-, any⟩
  · exact named_of_mem_keepers (List.mem_filter.mp (pickMin_mem _ _ bound)).1
  · exact named_of_mem_keepers (pickMin_mem _ _ any)

/-- The listener a cookie answers for has the same Diffserv field. -/
theorem KeptAlike.service (same : KeptAlike cs cs' pre) (unset : Nat) (pair : Lookup.Pair AddressesRoutes.Address) :
    (firstKeeper cs pre pair).map (listenerDiffservAt unset cs pre) =
      (firstKeeper cs' pre pair).map (listenerDiffservAt unset cs' pre) := by
  have first : firstKeeper cs pre pair = firstKeeper cs' pre pair := by
    unfold firstKeeper
    rw [same.keepers, List.filter_congr fun _ keeps => by rw [same.keptAt (named_of_mem_keepers keeps)]]
  rw [← first]
  refine Option.map_congr fun n picked => ?_
  unfold listenerDiffservAt
  obtain ⟨one, other⟩ | ⟨c, c', _, one, other⟩ := same.at_name (named_of_firstKeeper picked)
  · rw [one, other]
  · simp only [one, other, TcpLayerTopDataAgreedIndep.phase_agreed_indep c.agreed c'.agreed]

end TcpLayerCookie
