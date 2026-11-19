import DnsEngineRust.Rel

/-! # The spec state an engine state shows (brief step 3, item 1)

`viewOf` reads the spec state off a translated engine as a function.
`Rel` determines the spec state (`Rel.view_eq`), so the relation is an
invariant of the engine state alone (`Inv`) together with `s = viewOf cfg st`
(`rel_iff`). This is the `view` of the closing `Interface.Engine`.

`zones` is read as the spec's empty value, as `Rel` pins it (brief
correction 6): no Rust input installs a zone before step 5. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dns

namespace DnsEngineRust

set_option linter.unusedSectionVars false

variable {B : Type} [ob : message.Octets B] {L S A C Q P X : Usize} {cfg : DnsEngine.Config}

/-- The items of a queue, oldest first: the `len` slots from `head`,
wrapping at `N`. -/
def queueContents {T : Type} {N : Usize} (q : fictionet_core.queue.Queue T N) : List T :=
  (List.range q.len.val).filterMap fun k => (q.slots.val[QueueProofs.pos N.val q.head.val k]?).join

theorem filterMap_range_getElem? {T : Type} (xs : List T) :
    (List.range xs.length).filterMap (fun k => xs[k]?) = xs := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton ys a ih =>
    rw [List.length_append, List.length_singleton, List.range_succ, List.filterMap_append]
    have hleft : (List.range ys.length).filterMap (fun k => (ys ++ [a])[k]?) =
        (List.range ys.length).filterMap (fun k => ys[k]?) := by
      apply List.filterMap_congr
      intro k hk
      rw [List.mem_range] at hk
      rw [List.getElem?_append_left hk]
    rw [hleft, ih]
    simp

theorem queueContents_of_holds {T : Type} {N : Usize} {q : fictionet_core.queue.Queue T N}
    {xs : List T} (h : QueueProofs.Holds q xs) : queueContents q = xs := by
  obtain ⟨hlen, -, -, hslots⟩ := h
  unfold queueContents
  rw [hlen]
  have hcongr : (List.range xs.length).filterMap
      (fun k => (q.slots.val[QueueProofs.pos N.val q.head.val k]?).join) =
      (List.range xs.length).filterMap (fun k => xs[k]?) := by
    apply List.filterMap_congr
    intro k hk
    rw [List.mem_range] at hk
    rw [hslots k hk, List.getElem?_eq_getElem hk]
    rfl
  rw [hcongr, filterMap_range_getElem?]

/-- The spec state the engine state shows. -/
noncomputable def viewOf (cfg : DnsEngine.Config) (st : Dns B L S A C Q P X) : DnsEngine.State :=
  { now := st.now.val
    zones := []
    lookups := (live st.lookups).map pendView
    asked := (queueContents st.asked).map askedView
    connections := (st.connections.val.take st.connection_count.val).map connView
    rtts := (live st.rtts).map rttView
    draws := (st.draw.map drawView).toList
    opening := (st.opening.val.take st.opening_count.val).map openView
    output := (queueContents st.output).map (outView cfg st.lookups.rows)
    nextHandle := st.next_handle.val
    serverIdleOverride := st.server_idle.map (fun x => x.val) }

/-- `Rel` is functional: the spec state is the one the engine shows. -/
theorem Rel.view_eq {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s) :
    s = viewOf cfg st := by
  obtain ⟨xs, hx, hout, -⟩ := h.output
  obtain ⟨ys, hy, hask⟩ := h.asked
  cases s
  simp only [viewOf, DnsEngine.State.mk.injEq]
  exact ⟨h.now, h.zones, h.lookups, by rw [queueContents_of_holds hy]; exact hask,
    h.connections, h.rtts, h.draws, h.opening,
    by rw [queueContents_of_holds hx]; exact hout, h.nextHandle, h.idle⟩

/-- The relation's invariant on the engine state alone. -/
def Inv (cfg : DnsEngine.Config) (st : Dns B L S A C Q P X) : Prop := Rel cfg st (viewOf cfg st)

theorem rel_iff {st : Dns B L S A C Q P X} {s : DnsEngine.State} :
    Rel cfg st s ↔ Inv cfg st ∧ s = viewOf cfg st := by
  constructor
  · intro h
    have he := h.view_eq
    subst he
    exact ⟨h, rfl⟩
  · rintro ⟨h, rfl⟩
    exact h

/-- Brief correction 7 on the engine side: in a related spec state every
transmission asks its lookup's current question, because `pendView` gives
each one the row's current question. With
`DnsEngine.Interface.reachable_attemptsCurrent` (every reachable spec state
has this shape) the view stays right where the spec changes a question.
`Rel` implies it, so it is not a separate field. -/
theorem Rel.attemptsCurrent {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s) :
    ∀ p ∈ s.lookups, ∀ a ∈ p.attempts, a.question = p.current := by
  rw [h.lookups]
  intro p hp a ha
  obtain ⟨q, -, rfl⟩ := List.mem_map.mp hp
  obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha
  rfl

end DnsEngineRust

#print axioms DnsEngineRust.queueContents_of_holds
#print axioms DnsEngineRust.Rel.view_eq
#print axioms DnsEngineRust.rel_iff
#print axioms DnsEngineRust.Rel.attemptsCurrent
