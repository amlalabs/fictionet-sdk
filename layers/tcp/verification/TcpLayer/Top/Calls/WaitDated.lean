import TcpLayer.Lemmas.ReceiveGives.Answer
import TcpLayer.Top.Calls.AloneOver
import TcpLayer.Top.Calls.Relation
import TcpLayer.Top.Join.NamesGiven

/-! # A segment on a connection's record is no older than the event that put it there

`wait_dated`: an entry from which the time without an answer counts (`StartsWait`) came with an event of TCP's log that
is not later. `wait_since`: one that came later on a record is no older than the ones before it. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l es : List TcpSettleEv} {h : List LayerEvSettle}
  {nm : Nat} {x : Tagged Msg} {e : Entry Msg}

/-- For one event, whose entries are in the order of their times. -/
private theorem dated_of_event {c : CallsEv Msg} (resets : OwedResets [c])
    (ordered : ((subLog nm (toHostLog [c])).map Tagged.ev).Pairwise fun a b =>
      ∀ ta tb, a.time = some ta → b.time = some tb → ta ≤ tb)
    (inside : x ∈ subLog nm (toHostLog [c])) (is : x.ev = .entry e) (starts : StartsWait e) :
    ∃ t, c.time = some t ∧ t ≤ e.time := by
  obtain ⟨pair, opens, ev⟩ := x
  obtain rfl : ev = .entry e := is
  cases c with
  | host he =>
    cases he with
    | conn n z =>
      simp only [toHostLog, subLog] at inside
      split at inside
      · obtain rfl := List.mem_singleton.mp inside
        exact ⟨_, rfl, le_refl _⟩
      · cases inside
    | _ => simp [toHostLog, subLog] at inside
  | connRstOwe t n pair y m tx more =>
    have reset := (resets _ _ _ _ _ _ _ List.mem_cons_self).2
    simp only [toHostLog, subLog] at inside
    split at inside <;> simp at inside
    rcases inside with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
    · exact starts.elim
    · exact (Bool.false_ne_true (starts.symm.trans reset)).elim
  | release _ _ mark | pathLimited _ _ _ _ _ _ mark | unsentSeg _ _ _ _ _ mark =>
    cases mark <;> simp only [toHostLog, subLog] at inside ordered <;> split at inside <;>
      simp_all [subLog, Ev.time, Entry.time, CallsEv.time] <;> grind [StartsWait, Entry.time]
  | _ =>
    simp only [toHostLog, subLog] at inside ordered
    first
      | cases inside
      | (split at inside <;> simp_all [Ev.time, Entry.time, CallsEv.time]
         all_goals grind [StartsWait, Entry.time])

theorem wait_dated (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {before more : List TcpSettleEv}
    (split : l = before ++ more) (inside : x ∈ subLog nm (toHostLog (project more))) (is : x.ev = .entry e)
    (starts : StartsWait e) : ∃ c, .base c ∈ more ∧ ∃ t, c.time = some t ∧ t ≤ e.time := by
  obtain ⟨-, _, base, -⟩ := rel
  obtain ⟨cs, reads, -, -⟩ := base.witness
  have resets := base.clock_inv.owed_resets
  subst split
  have ordered := (reads.1 nm (mem_names_of_conn_mem (Uniq.mem_subLog (by
    rw [project_append, subLog_hostLog_append]; exact List.mem_append_right _ inside)))).2.2.2.2.2.2.1
  obtain ⟨c, ofC, here⟩ := mem_subLog_hostLog inside
  rcases TcpLayerReceiveGives.mem_project ofC with there | ⟨_, _, rfl⟩
  · obtain ⟨past, later, cut⟩ := List.append_of_mem ofC
    rw [project_append, cut, ← List.singleton_append, subLog_hostLog_append, subLog_hostLog_append,
      subLog_hostLog_append, List.map_append, List.map_append, List.map_append] at ordered
    exact ⟨c, there, dated_of_event (fun _ _ _ _ _ _ _ member => resets _ _ _ _ _ _ _ (by
      rw [project_append]; exact List.mem_append_right _ (List.mem_singleton.mp member ▸ ofC)))
      (List.pairwise_append.mp (List.pairwise_append.mp (List.pairwise_append.mp ordered).2.1).2.1).1 here is starts⟩
  · cases here

theorem wait_since (rel : TcpRel mem laws config key cookieKey deviceMtu s (l ++ es) h) {y : Tagged Msg} {f : Entry Msg}
    (first : x ∈ subLog nm (toHostLog (project l))) (is : x.ev = .entry e) (starts : StartsWait e)
    (inside : y ∈ subLog nm (toHostLog (project (l ++ es)))) (is' : y.ev = .entry f) (starts' : StartsWait f) :
    ∃ z ∈ subLog nm (toHostLog (project l)), ∃ e, z.ev = .entry e ∧ StartsWait e ∧ e.time ≤ f.time := by
  obtain ⟨-, _, base, -⟩ := rel
  obtain ⟨cs, reads, -, -⟩ := base.witness
  have ordered := (reads.1 nm (mem_names_of_conn_mem (Uniq.mem_subLog inside))).2.2.2.2.2.2.1
  rw [project_append, subLog_hostLog_append] at inside ordered
  rcases List.mem_append.mp inside with old | new
  · exact ⟨y, old, f, is', starts', le_rfl⟩
  · rw [List.map_append] at ordered
    exact ⟨x, first, e, is, starts, (List.pairwise_append.mp ordered).2.2 _ (List.mem_map_of_mem first) _
      (List.mem_map_of_mem new) _ _ (congrArg Ev.time is) (congrArg Ev.time is')⟩

end TcpTop
