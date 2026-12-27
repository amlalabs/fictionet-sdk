import TcpLayer.Lemmas.Late.SameEvents
import TcpLayer.Lemmas.ReceiveGives.Cut

/-! # The connection of a record after the first part of its events

`xs` reads a record's events `tl₁` and `ys` reads `tl₁ ++ tl₂`. A connection open in `ys` that had events by the end of
`tl₁` is the last one of `xs`, with the events it had by then. -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.HostCalls.Uniq
open TcpLayerReceiveGives

set_option autoImplicit false

namespace TcpLayerLate

variable {Secret M : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
  {cfg : EndpointConfig} {tl₁ tl₂ : List (Tagged M)} {xs ys : List (Inc M)}
  {s₁ s₂ : Inc M → Nat → List (Option Bool)} {h₁ h₂ : Inc M → Bool}

/-- A record is in an earlier log while the events of the logs before the last are not over. -/
private theorem current_front (last : Inc M) : ∀ (front : List (Inc M)) {n : Nat} {now : Inc M × List (Ev M)},
    n < (front.map fun z => z.own).flatten.length → current (front ++ [last]) n = some now → now.1 ∈ front
  | [], _, _, less, _ => by simp at less
  | [c], n, now, less, at_ => by
    have : n < c.own.length := by simpa using less
    simp only [List.cons_append, List.nil_append, current, this, ↓reduceIte, Option.some.injEq] at at_
    exact at_ ▸ List.mem_cons_self
  | c :: d :: rest, n, now, less, at_ => by
    simp only [List.cons_append, current] at at_
    split at at_
    · cases at_; exact List.mem_cons_self
    · refine List.mem_cons_of_mem _ (current_front last (d :: rest) (n := n - c.own.length) ?_ at_)
      simp only [List.map_cons, List.flatten_cons, List.length_append] at less ⊢
      omega

/-- Before its first event a record is in a log with what that log carried. -/
theorem current_start : ∀ {zs : List (Inc M)} {c : Inc M} {before : List (Ev M)},
    current zs 0 = some (c, before) → ∃ k : Nat, zs[k]? = some c ∧ before = c.carried
  | [], _, _, at_ => by cases at_
  | [z], c, before, at_ => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj at_)
    exact ⟨0, rfl, by simp⟩
  | z :: w :: rest, c, before, at_ => by
    unfold current at at_
    split at at_
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj at_)
      exact ⟨0, rfl, by simp⟩
    · rw [Nat.zero_sub] at at_
      obtain ⟨k, inside, is⟩ := current_start at_
      exact ⟨k + 1, inside, is⟩

/-- A record whose last connection has not ended is in it once it is in it. -/
theorem current_of_live {front : List (Inc M)} {c : Inc M} (linked : Linked none ((front ++ [c]).map Inc.toConn))
    (live : ended c.proto = false) {n : Nat} {before : List (Ev M)}
    (now_ : current (front ++ [c]) n = some (c, before)) :
    ∃ i, n = (front.map fun z => z.own).flatten.length + i ∧ before = c.carried ++ c.own.take i := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt fun less => Bool.false_ne_true
    (live.symm.trans (ended_of_mem_init_linked front c linked c (current_front c front less now_))))
  rw [current_in_last] at now_
  exact ⟨i, rfl, (Prod.mk.inj (Option.some.inj now_)).2.symm⟩

/-- It is there from then on, with more events. -/
theorem current_grows {zs : List (Inc M)} {c : Inc M} (linked : Linked none (zs.map Inc.toConn))
    (last : zs.getLast? = some c) (live : ended c.proto = false) {n m : Nat} {before : List (Ev M)}
    (at_ : current zs n = some (c, before)) (le : n ≤ m) :
    ∃ now, current zs m = some (c, now) ∧ before <+: now := by
  obtain ⟨front, rfl⟩ := List.getLast?_eq_some_iff.mp last
  obtain ⟨i, rfl, rfl⟩ := current_of_live linked live at_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le le
  exact ⟨_, by rw [Nat.add_assoc, current_in_last],
    (List.prefix_append_right_inj _).mpr (List.take_prefix_take_left (Nat.le_add_right _ _))⟩

theorem events_before (one : RecReads cfgOf secret tolPpm cfg tl₁ xs s₁ h₁)
    (two : RecReads cfgOf secret tolPpm cfg (tl₁ ++ tl₂) ys s₂ h₂) (stays : Stays (tl₁ ++ tl₂))
    (cleanReopen : AllReopenClean xs) (cleanListen : AllListenStartClean xs) (cleanRight : AllListenStartClean ys)
    {c : Inc M} {before : List (Ev M)} (last : ys.getLast? = some c) (live : ended c.proto = false)
    (now_ : current ys tl₁.length = some (c, before)) (some_ : proj (entries before) ≠ []) :
    ∃ c₀, xs.getLast? = some c₀ ∧ c₀.proto = proj (entries before) ∧ before <+: c.log ∧ xs.length = ys.length := by
  obtain ⟨front, rfl⟩ := List.getLast?_eq_some_iff.mp last
  have atC : (front ++ [c])[front.length]? = some c := by simp
  have quiet := carried_quiet two stays cleanRight atC
  obtain ⟨i, long, rfl⟩ := current_of_live two.2.1 live now_
  have own : tl₁.map Tagged.ev = (front.map fun z => z.own).flatten ++ c.own.take i := by
    have := congrArg (List.take tl₁.length) two.2.2.2.2.2.1
    rw [List.map_append, List.take_left' (List.length_map _), long, List.map_append, List.flatten_append,
      List.take_length_add_append] at this
    simpa using this
  rw [entries_append, proj_append, quiet, List.nil_append] at some_ ⊢
  have events : ((xs.map pevs).flatten) = (front.map pevs).flatten ++ proj (entries (c.own.take i)) := by
    rw [← proj_entries_flatten, ← one.2.2.2.2.2.1, own, entries_append, proj_append, proj_entries_flatten]
  obtain ⟨⟨_, _, rfl, -⟩, -⟩ := id one
  obtain ⟨init, c₀, split⟩ := List.eq_nil_or_concat .. |>.resolve_left (List.cons_ne_nil _ _)
  rw [List.concat_eq_append] at split
  rw [split] at one events cleanReopen cleanListen ⊢
  have at₀ : (init ++ [c₀])[init.length]? = some c₀ := by simp
  have fronts := front_events one two cleanReopen cleanListen init.length (by simp)
  have proto₀ : c₀.proto = pevs c₀ := by
    rw [proto_eq_carried_append_pevs, carried_quiet one (fun r member => stays r (by
      rw [List.map_append, entries_append, proj_append]; exact List.mem_append_left _ member)) cleanListen at₀,
      List.nil_append]
  rw [List.take_left' rfl] at fronts
  simp only [List.map_append, List.flatten_append, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.append_nil] at events
  suffices same : init.length = front.length by
    refine ⟨c₀, by simp, ?_, (List.prefix_append_right_inj _).mpr (List.take_prefix _ _), by simp [same]⟩
    rw [fronts, List.take_left' same.symm] at events
    rw [proto₀]
    exact List.append_cancel_left events
  rcases Nat.lt_trichotomy init.length front.length with less | same | more
  · -- An earlier log of `ys` would have all the events of `tl₁`.
    exfalso
    have size := congrArg List.length events
    have atY : (front ++ [c])[init.length]? = some front[init.length] := by
      rw [List.getElem?_append_left less]; exact List.getElem?_eq_getElem less
    have next := front_succ atY
    have within := front_le (front ++ [c]) (show init.length + 1 ≤ front.length from less)
    rw [List.take_left' rfl] at within
    rw [← fronts] at next
    rw [List.length_append, List.length_append] at size
    have pos := List.length_pos_iff.mpr some_
    obtain ⟨y, _, ext, atY', -, -, -, same, -⟩ := align_longer one two cleanReopen cleanListen at₀ (by
      rw [proto₀]; intro none_; rw [none_, List.length_nil] at size; omega)
    obtain rfl := Option.some.inj (atY.symm.trans atY')
    rw [same, List.length_append] at next
    omega
  · exact same
  · -- The connection would have ended by the end of `tl₁`.
    exfalso
    have atX : (init ++ [c₀])[front.length]? = some init[front.length] := by
      rw [List.getElem?_append_left more]; exact List.getElem?_eq_getElem more
    have over := ended_of_lt_pred one.2.1 atX (by simp; omega)
    obtain ⟨y, p, ext, atY, -, rel, eq, -, none_, -⟩ :=
      align_longer one two cleanReopen cleanListen atX (proto_ne_nil_of_ended over)
    obtain rfl := Option.some.inj (atC.symm.trans atY)
    rw [none_ over, List.append_nil] at eq
    rw [← eq] at rel
    exact Bool.false_ne_true (live.symm.trans ((ended_protoRel rel).symm.trans over))

end TcpLayerLate
