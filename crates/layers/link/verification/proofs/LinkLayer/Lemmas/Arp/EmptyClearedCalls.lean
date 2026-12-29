import LinkLayer.Effect.Entry
import LinkLayer.Lemmas.Arp.EmptyCleared
import LinkLayer.Lemmas.Arp.Hint.Coherent
import LinkLayer.Lemmas.Broadcasts.Visit

/-! # Every call keeps an empty row cleared -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkEffect

set_option autoImplicit false

namespace LinkLayerArp

variable {lm : _root_.Link.Calls.LinkMemory}

theorem emptyClearedKeeper : Keeper (lm := lm) fun s => EmptyCleared s.neighbours where
  advance _ h := h
  unch h same _ := by rw [same.1]; exact h
  dfs h run := h.destination run
  resolve4 h _ run := h.resolve4 run
  requestHeader h run := h.requestHeader run
  writeRequest h run := h.writeRequest run
  failDueArp h _ run := h.failDueArp run
  arp _ h run := h.arp run
  notice _ _ h := h

/-- A new link's rows are cleared. -/
theorem EmptyCleared.new {config : memory.Config} {arenas : lm.Arenas} {medium : Medium}
    {address : Std.Array U8 6#usize} {sources : Sources} {deviceMtu : U32} {s : lm.State}
    (ran : Link.new lm.mem config arenas medium address sources deviceMtu = ok (some s)) : EmptyCleared s.neighbours := by
  intro n member _
  rw [link_new_rows config arenas medium address sources deviceMtu s ran] at member
  rw [List.eq_of_mem_replicate member]
  simp [LinkEffect.no_neighbour_eq]

/-- A new list of broadcasts keeps the empty rows cleared, and clears the rows it empties. -/
theorem EmptyCleared.set_ipv4_broadcasts {a b : lm.State} {broadcasts : Slice U32} (h : EmptyCleared a.neighbours)
    (ran : Link.set_ipv4_broadcasts lm.mem a broadcasts = ok b) : EmptyCleared b.neighbours := by
  obtain ⟨w, run⟩ := (set_ipv4_broadcasts_effect lm.mem a broadcasts b).mp ran
  have looped : ∀ {x y : lm.State} {at_ : Usize}, LinkLayerBroadcasts.Visits x at_ y →
      EmptyCleared x.neighbours → EmptyCleared y.neighbours := by
    classical
    intro x y at_ visits old
    induction visits with
    | done _ => exact old
    | @step cur final at_ next row rows _ here _ wrote _ ih =>
      refine ih (old.written (rows := cur.neighbours) wrote fun empty => ?_)
      have before := old row (List.mem_of_getElem? here)
      rcases LinkLayerBroadcasts.visited_cases cur row with ⟨_, is⟩ | ⟨_, _, is⟩ | ⟨_, _, is⟩ <;> rw [is] at empty ⊢
      · exact before empty
      · exact ⟨rfl, rfl⟩
      · cases empty
  have after := looped (LinkLayerBroadcasts.visits_of_run run.loopRun) h
  have trimmed := (trim_neighbours_effect lm.mem w.afterLoop w.afterTrim).mp run.trimCall
  rw [run.outEq]
  generalize w.afterTrim = afterTrim at trimmed
  cases trimmed
  exact after

end LinkLayerArp
