import RfcFormTcpCalls.RefusalDue
import RfcFormTcpUniqPaws
import RfcFormTcpUniqDeadlines

/-! # `RefusalDue` in every reading of a log

Two readings of a log cut it at the same places, so they see the same segments refused and the same
answers. A log and a longer one have readings that fit in the same way. -/

open Machines
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpProtoSpec
namespace HostCalls
namespace Uniq

/-! ## Places -/

/-- Lists cut at the same places, of which the second has `E` more at its end. -/
private theorem same_place {A : Type} {E : List A} :
    ∀ (xs ys : List (List A)), ys.flatten = xs.flatten ++ E →
      (∀ (k : Nat) a, xs[k]? = some a → (a = [] ∧ k + 1 = xs.length) ∨
        ∃ e, ys[k]? = some (a ++ e) ∧ (e = [] ∨ k + 1 = xs.length)) →
      ∀ (k q : Nat) b x, ys[k]? = some b → b[q]? = some x →
        (∃ a, xs[k]? = some a ∧ a[q]? = some x) ∨ x ∈ E
  | [], ys, whole, _, k, q, b, x, at_, in_ => by
    refine .inr ?_
    rw [List.flatten_nil, List.nil_append] at whole
    rw [← whole]
    exact List.mem_flatten.mpr ⟨b, List.mem_of_getElem? at_, List.mem_of_getElem? in_⟩
  | a :: xs, ys, whole, fits, k, q, b, x, at_, in_ => by
    rcases fits 0 a rfl with ⟨rfl, last⟩ | ⟨e, first, kind⟩
    · obtain rfl : xs = [] := List.length_eq_zero_iff.mp (by simpa using last.symm)
      refine .inr ?_
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.nil_append] at whole
      rw [← whole]
      exact List.mem_flatten.mpr ⟨b, List.mem_of_getElem? at_, List.mem_of_getElem? in_⟩
    · cases ys with
      | nil => cases first
      | cons d ys =>
        obtain rfl : d = a ++ e := Option.some.inj first
        rw [List.flatten_cons, List.flatten_cons, List.append_assoc, List.append_assoc,
          List.append_cancel_left_eq] at whole
        have inside (last : xs = []) {z : A} (member : z ∈ e ++ ys.flatten) : z ∈ E := by
          subst last
          rw [whole] at member
          simpa using member
        cases k with
        | zero =>
          obtain rfl : a ++ e = b := Option.some.inj at_
          rcases Nat.lt_or_ge q a.length with before | after
          · exact .inl ⟨a, rfl, by rwa [List.getElem?_append_left before] at in_⟩
          · rw [List.getElem?_append_right after] at in_
            rcases kind with rfl | last
            · cases in_
            · exact .inr (inside (List.length_eq_zero_iff.mp (by simpa using last.symm))
                (List.mem_append_left _ (List.mem_of_getElem? in_)))
        | succ k =>
          rcases kind with rfl | last
          · exact same_place xs ys whole (fun j c atj => by
              rcases fits (j + 1) c atj with ⟨none_, last⟩ | ⟨e, found, kind⟩
              · exact .inl ⟨none_, by simpa using last⟩
              · exact .inr ⟨e, found, kind.imp_right fun last => by simpa using last⟩) k q b x at_ in_
          · exact .inr (inside (List.length_eq_zero_iff.mp (by simpa using last.symm))
              (List.mem_append_right _ (List.mem_flatten.mpr
                ⟨b, List.mem_of_getElem? at_, List.mem_of_getElem? in_⟩)))

section Logs

variable {Secret Message : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
  {cfg : EndpointConfig} {tl more : List (Tagged Message)} {xs₁ xs₂ xs : List (Inc Message)}
  {s₁ s₂ s : Inc Message → Nat → List (Option Bool)} {h₁ h₂ h : Inc Message → Bool}
  {log log' : List (CallsEv Message)} {nm T : Nat}

/-- Only the last connection log is one that did not end. -/
theorem open_is_last (reads : RecReads cfgOf secret tolPpm cfg tl xs s h) {k : Nat}
    {c : Inc Message} (at_ : xs[k]? = some c) (live : ended c.proto = false) :
    k + 1 = xs.length := by
  obtain ⟨within, _⟩ := List.getElem?_eq_some_iff.mp at_
  have nonempty : xs ≠ [] := fun none_ => by simp [none_] at within
  rcases Nat.lt_or_ge (k + 1) xs.length with before | last
  · have member : c ∈ xs.dropLast := by
      refine List.mem_iff_getElem?.mpr ⟨k, ?_⟩
      rw [List.getElem?_dropLast, ite_eq_left (by omega)]
      exact at_
    have linked := reads.2.1
    rw [← List.dropLast_append_getLast nonempty] at linked
    have over := ended_of_mem_init_linked xs.dropLast (xs.getLast nonempty) linked c member
    rw [live] at over
    cases over
  · omega

theorem getLast_of_open (reads : RecReads cfgOf secret tolPpm cfg tl xs s h) {k : Nat}
    {c : Inc Message} (at_ : xs[k]? = some c) (live : ended c.proto = false) :
    xs.getLast? = some c := by
  rw [List.getLast?_eq_getElem?, ← open_is_last reads at_ live, Nat.add_sub_cancel]
  exact at_

/-- A refused segment is among the connection log's own events, and is not its first. -/
theorem refused_is_own (reads : RecReads cfgOf secret tolPpm cfg tl xs s h) {c : Inc Message}
    (member : c ∈ xs) {i : Nat} {x : Rx} (found : c.proto[i]? = some (.received x))
    (refused : x.d.verdict = .rejectSendAck) :
    0 < i ∧ (proj (entries c.carried)).length ≤ i := by
  obtain ⟨net, -, -, trace⟩ := reads.2.2.2.2.2.2.2.2 c member
  have recv := (trace.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2 _ (mem_withPrefix_of_getElem? _ found)).2.2.2.2.2.2
  obtain ⟨_, _, seen, used, _⟩ := recv.refused_old_tsval refused
  have late : 0 < i := by
    rcases Nat.eq_zero_or_pos i with rfl | pos
    · cases seen
    · exact pos
  refine ⟨late, Nat.le_of_not_lt fun early => ?_⟩
  unfold tsOkNow at used
  simp only [Bool.and_eq_true] at used
  have stamped : ((ourSyns (c.proto.take i)).any fun s => !s.tsValues.isEmpty) = true := used.2
  have none_ := no_own_syn_carried reads member
  rw [proto_eq_carried_append_pevs, List.take_append_of_le_length (Nat.le_of_lt early)] at stamped
  rw [← List.take_append_drop i (proj (entries c.carried)), ourSyns_append, List.append_eq_nil_iff] at none_
  rw [none_.1] at stamped
  cases stamped

/-! ## The same log -/

/-- The answers in two connection logs that differ at most in their first arrival. -/
theorem answered_protoRel {p q : List Event} (rel : ProtoRel p q) {i : Nat} (late : 0 < i) {x : Rx}
    (answered : AnsweredInTime log nm p i x) : AnsweredInTime log nm q i x := by
  rcases answered with ⟨k, t, past, found, rest⟩ | ⟨k, e, past, found, soon, over⟩
  · exact .inl ⟨k, t, past, (rel.getElem?_pos (by omega)).symm.trans found, rest⟩
  · exact .inr ⟨k, e, past, (rel.getElem?_pos (by omega)).symm.trans found, soon,
      (ended_protoRel (rel.take (k + 1))).symm.trans over⟩

/-- If the segments refused in one reading are answered, so are those in every reading. -/
theorem due_every_reading (one : RecReads cfgOf secret tolPpm cfg tl xs₁ s₁ h₁)
    (two : RecReads cfgOf secret tolPpm cfg tl xs₂ s₂ h₂) (reopens : AllReopenClean xs₁)
    (listens : AllListenStartClean xs₁) (due : ∀ c ∈ xs₁, RefusalDue log nm c.proto T) :
    ∀ c ∈ xs₂, RefusalDue log nm c.proto T := by
  intro c member i x found refused kept
  obtain ⟨late, own⟩ := refused_is_own two member found refused
  have events : pevs c ≠ [] := fun none_ => by
    have inside := (List.getElem?_eq_some_iff.mp found).1
    rw [proto_eq_carried_append_pevs, none_, List.append_nil] at inside
    omega
  obtain ⟨d, inOne, rel⟩ := recReads_proto_back one two reopens listens member events
  exact (due d inOne i x ((rel.getElem?_pos late).trans found) refused kept).imp_left
    (answered_protoRel rel late)

theorem answered_every_reading (one : RecReads cfgOf secret tolPpm cfg tl xs₁ s₁ h₁)
    (two : RecReads cfgOf secret tolPpm cfg tl xs₂ s₂ h₂) (reopens : AllReopenClean xs₁)
    (listens : AllListenStartClean xs₁)
    (all : ∀ c ∈ xs₁, ∀ i x, c.proto[i]? = some (.received x) → x.d.verdict = .rejectSendAck →
      x.d.action ≠ .dropSilent → AnsweredInTime log nm c.proto i x) :
    ∀ c ∈ xs₂, ∀ i x, c.proto[i]? = some (.received x) → x.d.verdict = .rejectSendAck →
      x.d.action ≠ .dropSilent → AnsweredInTime log nm c.proto i x := by
  intro c member i x found refused kept
  obtain ⟨late, own⟩ := refused_is_own two member found refused
  have events : pevs c ≠ [] := fun none_ => by
    have inside := (List.getElem?_eq_some_iff.mp found).1
    rw [proto_eq_carried_append_pevs, none_, List.append_nil] at inside
    omega
  obtain ⟨d, inOne, rel⟩ := recReads_proto_back one two reopens listens member events
  exact answered_protoRel rel late (all d inOne i x ((rel.getElem?_pos late).trans found) refused kept)

/-! ## A longer log -/

/-- What a longer log answers after `T` was still due at `T`. -/
theorem due_of_longer (one : RecReads cfgOf secret tolPpm cfg tl xs₁ s₁ h₁)
    (two : RecReads cfgOf secret tolPpm cfg (tl ++ more) xs₂ s₂ h₂) (reopens : AllReopenClean xs₁)
    (listens : AllListenStartClean xs₁)
    (later : ∀ e ∈ proj (entries (more.map Tagged.ev)), T ≤ e.time)
    (defers : ∀ x, AckDeferredBelow log' nm x → InTime log nm x T)
    (all : ∀ c ∈ xs₂, ∀ i x, c.proto[i]? = some (.received x) → x.d.verdict = .rejectSendAck →
      x.d.action ≠ .dropSilent → AnsweredInTime log' nm c.proto i x) :
    ∀ c ∈ xs₁, RefusalDue log nm c.proto T := by
  intro c member i x found refused kept
  obtain ⟨late, -⟩ := refused_is_own one member found refused
  have inside := (List.getElem?_eq_some_iff.mp found).1
  -- The part of a connection log of the longer log that the shorter has.
  obtain ⟨d, inTwo, p, ext, rel, split, after⟩ : ∃ d ∈ xs₂, ∃ p ext, ProtoRel c.proto p ∧
      d.proto = p ++ ext ∧ ∀ e ∈ ext, T ≤ e.time := by
    rcases recReads_proto_align_owned one two reopens listens c member with
      empty | ⟨d, rest, suffix, closed, live⟩
    · rw [empty] at inside; exact absurd inside (Nat.not_lt_zero _)
    · have inTwo : d ∈ xs₂ := suffix.subset List.mem_cons_self
      cases over : ended c.proto with
      | true => exact ⟨d, inTwo, d.proto, [], closed over, by simp, fun _ member => by cases member⟩
      | false =>
        obtain ⟨p, ext, rel, split, -, last⟩ := live over
        obtain ⟨k, at_⟩ := List.mem_iff_getElem?.mp member
        exact ⟨d, inTwo, p, ext, rel, split,
          fun e inExt => later e ((last (getLast_of_open one at_ over)).1 e inExt)⟩
  have long : i < p.length := rel.length ▸ inside
  have here : d.proto[i]? = some (.received x) := by
    rw [split, List.getElem?_append_left long, ← rel.getElem?_pos late]
    exact found
  -- An answer in that part is the shorter log's; one after it comes at `T` or later.
  have back {t : Nat} (soon : InTime log' nm x t) : t < x.t + ackDelayMs ∨ InTime log nm x T :=
    soon.imp_right (defers x)
  rcases all d inTwo i x here refused kept with
    ⟨k, t, past, at_, soon, rest⟩ | ⟨k, e, past, at_, soon, over⟩
  · rcases back soon with soon | due
    · rw [split] at at_
      rcases Nat.lt_or_ge k p.length with before | behind
      · rw [List.getElem?_append_left before, ← rel.getElem?_pos (by omega)] at at_
        exact .inl (.inl ⟨k, t, past, at_, .inl soon, rest⟩)
      · rw [List.getElem?_append_right behind] at at_
        have := after _ (List.mem_of_getElem? at_)
        exact .inr (.inl (Nat.lt_of_le_of_lt this soon))
    · exact .inr due
  · rcases back soon with soon | due
    · rw [split] at at_ over
      rcases Nat.lt_or_ge k p.length with before | behind
      · rw [List.getElem?_append_left before, ← rel.getElem?_pos (by omega)] at at_
        rw [List.take_append_of_le_length before, ← ended_protoRel (rel.take (k + 1))] at over
        exact .inl (.inr ⟨k, e, past, at_, .inl soon, over⟩)
      · rw [List.getElem?_append_right behind] at at_
        have := after _ (List.mem_of_getElem? at_)
        exact .inr (.inl (Nat.lt_of_le_of_lt this soon))
    · exact .inr due

/-- A log that grows by events whose arrivals come at `T` or later has no more due at `T`. -/
theorem due_longer (one : RecReads cfgOf secret tolPpm cfg tl xs₁ s₁ h₁)
    (two : RecReads cfgOf secret tolPpm cfg (tl ++ more) xs₂ s₂ h₂) (reopens : AllReopenClean xs₁)
    (listens : AllListenStartClean xs₁)
    (later : ∀ x, Event.received x ∈ proj (entries (more.map Tagged.ev)) → T ≤ x.t)
    (defers : ∀ x, AckDeferredBelow log nm x → AckDeferredBelow log' nm x)
    (due : ∀ c ∈ xs₁, RefusalDue log nm c.proto T) :
    ∀ c ∈ xs₂, RefusalDue log' nm c.proto T := by
  intro c member i x found refused kept
  obtain ⟨late, own⟩ := refused_is_own two member found refused
  obtain ⟨k, at_⟩ := List.mem_iff_getElem?.mp member
  have owned : (pevs c)[i - (proj (entries c.carried)).length]? = some (.received x) := by
    rw [proto_eq_carried_append_pevs, List.getElem?_append_right own] at found
    exact found
  have whole : (xs₂.map pevs).flatten =
      (xs₁.map pevs).flatten ++ proj (entries (more.map Tagged.ev)) := by
    rw [← proj_entries_flatten, ← proj_entries_flatten, ← one.2.2.2.2.2.1, ← two.2.2.2.2.2.1,
      List.map_append, entries_append, proj_append]
  rcases same_place (xs₁.map pevs) (xs₂.map pevs) whole (fun j a atj => by
      rw [List.getElem?_map] at atj
      obtain ⟨d, atd, rfl⟩ := Option.map_eq_some_iff.mp atj
      rw [List.length_map]
      rcases recReads_proto_align_at one two reopens listens j d atd with
        empty | ⟨d', rest, dropped, -, closed, live⟩
      · have none_ : pevs d = [] := by
          rw [proto_eq_carried_append_pevs, List.append_eq_nil_iff] at empty
          exact empty.2
        exact .inl ⟨none_, open_is_last one atd (by rw [empty]; rfl)⟩
      · have atd' : xs₂[j]? = some d' := by rw [← List.head?_drop, dropped]; rfl
        cases over : ended d.proto with
        | true =>
          exact .inr ⟨[], by rw [List.getElem?_map, atd', Option.map_some, (closed over).2, List.append_nil],
            .inl rfl⟩
        | false =>
          obtain ⟨p, ext, -, -, same, -⟩ := live over
          exact .inr ⟨ext, by rw [List.getElem?_map, atd', Option.map_some, same],
            .inr (open_is_last one atd over)⟩)
    k _ _ _ (by rw [List.getElem?_map, at_]; rfl) owned with ⟨a, atA, inA⟩ | new
  · -- The segment is in the shorter log.
    rw [List.getElem?_map] at atA
    obtain ⟨d, atd, rfl⟩ := Option.map_eq_some_iff.mp atA
    have inOne := List.mem_of_getElem? atd
    rcases recReads_proto_align_at one two reopens listens k d atd with
      empty | ⟨d', rest, dropped, -, closed, live⟩
    · rw [proto_eq_carried_append_pevs, List.append_eq_nil_iff] at empty
      rw [empty.2] at inA
      cases inA
    · have atd' : xs₂[k]? = some d' := by rw [← List.head?_drop, dropped]; rfl
      obtain rfl : c = d' := Option.some.inj (at_.symm.trans atd')
      have finish {p ext : List Event} (rel : ProtoRel d.proto p) (split : c.proto = p ++ ext)
          (inside : i < p.length) : AnsweredInTime log' nm c.proto i x ∨ InTime log' nm x T := by
        rw [split, List.getElem?_append_left inside, ← rel.getElem?_pos late] at found
        refine (due d inOne i x found refused kept).imp (fun answered => ?_) (·.in_log (defers x))
        rw [split]
        exact ((answered_protoRel rel late answered).append ext).in_log (defers x)
      cases over : ended d.proto with
      | true =>
        obtain ⟨rel, -⟩ := closed over
        exact finish (ext := []) rel (by simp) (List.getElem?_eq_some_iff.mp found).1
      | false =>
        obtain ⟨p, ext, rel, split, same, -⟩ := live over
        refine finish rel split ?_
        have few := (List.getElem?_eq_some_iff.mp inA).1
        have lengths := congrArg List.length split
        rw [proto_eq_carried_append_pevs, same, List.length_append, List.length_append,
          List.length_append] at lengths
        omega
  · have := later x new
    exact .inr (.inl (by unfold ackDelayMs; omega))

end Logs

end Uniq
end HostCalls
end TcpProtoSpec
