import StackProofs.Acceptance.LeftOnly
import LayerRfc.Restrict

/-! # What a layer may leave alone, kept by its calls

`LeftOnly` is the clause of the whole-stack statement on the packets a layer left alone. `MeetsRfc.with_leftOnly`
keeps it beside the relation of a layer, for every layer. -/

open Aeneas Aeneas.Std Result fictionet_core
open Machines Machines.Rfc Machines.Calls

set_option autoImplicit false

namespace StackAccept

section Generic

variable {E B U W D Bl Ab Rq Ur Rd Rf Q A N : Type} {r : Rfc E B U W D}
  {rd : Reading B U W D (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)} {busy : List E → B → Prop}

/-- With nothing passed, no packet was left alone. -/
theorem LeftOnly.nil (log : List E) : LeftOnly r rd busy log ([] : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) := by
  intro before b after eq
  cases before <;> cases eq

/-- What a layer answers to an arrival is no packet left alone. -/
@[simp] theorem offered_not_mem_answer (b : Bl) (a : layer.Arrival Ab Rf) :
    (.offered b : Ev Bl Ab Rq Ur Rd Rf Q A N) ∉ answer a := by
  cases a <;> simp [answer]

/-- The log grows, and what passed since holds no packet left alone. -/
theorem LeftOnly.append {log more : List E} {events added : List (Ev Bl Ab Rq Ur Rd Rf Q A N)}
    (left : LeftOnly r rd busy log events) (taken : ∀ b, .offered b ∉ added) :
    LeftOnly r rd busy (log ++ more) (events ++ added) := by
  intro before b after eq
  rcases List.append_eq_append_iff.mp eq with ⟨rest, rfl, later⟩ | ⟨rest, earlier, later⟩
  · exact (taken b (by rw [later]; simp)).elim
  · cases rest with
    | nil =>
      have here : added = .offered b :: after := later.symm
      exact (taken b (by rw [here]; simp)).elim
    | cons first rest =>
      obtain ⟨rfl, -⟩ := List.cons.inj later
      obtain ⟨done, since, split, kept, control, held⟩ := left before b rest earlier
      exact ⟨done, since ++ more, by rw [split, List.append_assoc], kept, control, held⟩

/-- The log grows while what crossed stays as it was. -/
theorem LeftOnly.append_log {log more : List E} {events : List (Ev Bl Ab Rq Ur Rd Rf Q A N)}
    (left : LeftOnly r rd busy log events) :
    LeftOnly r rd busy (log ++ more) events := by
  simpa using left.append (more := more) (added := []) (fun _ h => nomatch h)

/-- The log stays as it was, and what passed since holds no packet left alone. -/
theorem LeftOnly.append_events {log : List E} {events added : List (Ev Bl Ab Rq Ur Rd Rf Q A N)}
    (left : LeftOnly r rd busy log events) (taken : ∀ b, .offered b ∉ added) :
    LeftOnly r rd busy log (events ++ added) := by
  simpa using left.append (more := []) taken

/-- The first of what crossed keeps the clause. -/
theorem LeftOnly.of_append {log : List E} {events added : List (Ev Bl Ab Rq Ur Rd Rf Q A N)}
    (left : LeftOnly r rd busy log (events ++ added)) : LeftOnly r rd busy log events := by
  rintro before b after rfl
  exact left before b (after ++ added) (by simp)

/-- One packet more is left alone, at a log whose rules were kept, when the rules let it be left
and `busy` holds. -/
theorem LeftOnly.leave {log : List E} {events : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} {b : Bl}
    (left : LeftOnly r rd busy log events) (kept : Kept r rd log events)
    (control : r.controlOnly log (rd.below (downs events) (.record b)))
    (held : busy log (rd.below (downs events) (.record b))) :
    LeftOnly r rd busy log (events ++ [.offered b]) := by
  have at_ : ∃ done later, log = done ++ later ∧ Kept r rd done events ∧
      r.controlOnly done (rd.below (downs events) (.record b)) ∧ busy done (rd.below (downs events) (.record b)) :=
    ⟨log, [], (List.append_nil log).symm, kept, control, held⟩
  intro before b' after eq
  rcases List.append_eq_append_iff.mp eq with ⟨rest, rfl, later⟩ | ⟨rest, earlier, later⟩
  · cases rest with
    | nil =>
      obtain ⟨same, -⟩ := List.cons.inj later
      cases same
      simpa using at_
    | cons first rest =>
      obtain ⟨-, empty⟩ := List.cons.inj later
      cases rest <;> cases empty
  · cases rest with
    | nil =>
      obtain ⟨same, -⟩ := List.cons.inj later
      cases same
      rw [List.append_nil] at earlier
      subst earlier
      exact at_
    | cons first rest =>
      obtain ⟨rfl, -⟩ := List.cons.inj later
      exact left before b' rest earlier

/-- A packet left alone takes nothing from the rules. -/
theorem _root_.Machines.Calls.Kept.offered {l : List E} {h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)}
    (kept : Kept r rd l h) (b : Bl) : Kept r rd l (h ++ [.offered b]) where
  allowed := kept.allowed
  below := by simpa [tookBelow_append, tookBelow] using kept.below
  above := by simpa [tookAbove_append, tookAbove] using kept.above
  up := by simpa [ups_append, ups, Ev.asUp, List.filterMap_cons] using kept.up
  down := by simpa [downs_append, downs, Ev.asDown, List.filterMap_cons] using kept.down

/-- Dropping a trailing `.offered` marker leaves `Kept` intact. -/
theorem kept_of_offered {l : List E} {h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} {b : Bl}
    (kept : Kept r rd l (h ++ [.offered b])) : Kept r rd l h where
  allowed := kept.allowed
  below := by simpa [tookBelow_append, tookBelow] using kept.below
  above := by simpa [tookAbove_append, tookAbove] using kept.above
  up := by
    have up := kept.up
    rw [ups_append, show ups [(.offered b : Ev Bl Ab Rq Ur Rd Rf Q A N)] = [] from rfl, List.append_nil] at up
    exact up
  down := by
    have down := kept.down
    rw [downs_append, show downs [(.offered b : Ev Bl Ab Rq Ur Rd Rf Q A N)] = [] from rfl, List.append_nil] at down
    exact down

end Generic

section Lift

variable {S Bl Ab Rq Rd Rf Ur N K E B U W D Q A : Type}
  {m : layer.Takes S Bl Ab Rf Ur Rq Rd N K} {api : Api S Q A} {r : Rfc E B U W D}
  {rd : Reading B U W D (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)}
  {bound : Nat} {back : Rf → Bl → Prop} {backUp : Ur → Ab → Prop}
  {Rel : S → List E → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
  {sized : Rq → Nat → Prop} {sizedDown : Rd → Nat → Prop} {wait : Bool} {ev : Option (Bl → Prop)}
  {busy : List E → B → Prop}

/-- An arrival as `MeetsRfc.arrive` says it, where a packet left alone keeps `LeftOnly`. -/
def ArrivesLeft (m : layer.Takes S Bl Ab Rf Ur Rq Rd N K) (r : Rfc E B U W D)
    (rd : Reading B U W D (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf))
    (back : Rf → Bl → Prop) (backUp : Ur → Ab → Prop)
    (Rel : S → List E → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop) (busy : List E → B → Prop)
    (ev : Option (Bl → Prop)) : Prop :=
  ∀ {s l h} (now : U64) (b : Bl), Rel s l h → withArrivalEvidence ev b
    (∃ a s', m.arrive s now b = ok (a, s') ∧ Hands back b a ∧
      ((∃ es, (a ≠ .Held → Rel s' (l ++ es) (h ++ .below b :: answer a)) ∧
        r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧
        (a = .Held → HeldThen m r backUp Rel s' (l ++ es) (h ++ [.below b]) now) ∧
        ∀ x, a = .Up x → ∀ why, backUp why x → ∃ s'' es', m.refused s' now why = ok s'' ∧
          Rel s'' (l ++ es ++ es') (h ++ .below b :: answer a ++ [.above (.refusal why)]) ∧
          r.At (r.clock (l ++ es) now) es' ∧
          OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∨
       (a = .Done ∧ (OwesPrepare m s now ∨ HeldBack m s now) ∧
        r.controlOnly l (rd.below (downs h) (.record b)) ∧
        ∃ es, Rel s' (l ++ es) (h ++ [.offered b]) ∧
        (LeftOnly r rd busy l h → LeftOnly r rd busy (l ++ es) (h ++ [.offered b])) ∧
        r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now))))

private theorem heldThen_with {s : S} {l : List E} {h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} {now : U64}
    (held : HeldThen m r backUp Rel s l h now) (left : LeftOnly r rd busy l h) :
    HeldThen m r backUp (fun s l h => Rel s l h ∧ LeftOnly r rd busy l h) s l h now := by
  obtain ⟨⟨s₁, es₁, ran₁, rel₁, at₁, on₁⟩, ⟨o, holds, each⟩⟩ := held
  refine ⟨⟨s₁, es₁, ran₁, ⟨rel₁, left.append (by simp)⟩, at₁, on₁⟩, ⟨o, holds, fun x is => ?_⟩⟩
  obtain ⟨⟨s₂, es₂, ran₂, rel₂, at₂, on₂⟩, refusals⟩ := each x is
  refine ⟨⟨s₂, es₂, ran₂, ⟨rel₂, left.append (by simp)⟩, at₂, on₂⟩, fun why holds => ?_⟩
  obtain ⟨k, keeps, s₃, es₃, ran₃, rel₃, at₃, on₃⟩ := refusals why holds
  exact ⟨k, keeps, s₃, es₃, ran₃, ⟨rel₃, left.append (by simp)⟩, at₃, on₃⟩

/-- **A layer that meets its rules keeps `LeftOnly` too**, when its arrivals do. No other call
leaves a packet. -/
theorem MeetsRfc.with_leftOnly
    (meets : MeetsRfc m api r rd bound back backUp Rel sized sizedDown wait ev)
    (arrives : ArrivesLeft m r rd back backUp Rel busy ev) :
    MeetsRfc m api r rd bound back backUp (fun s l h => Rel s l h ∧ LeftOnly r rd busy l h)
      sized sizedDown wait ev where
  kept rel := meets.kept rel.1
  arrive now b rel := by
    refine withArrivalEvidence_mono (fun taken => ?_) (arrives now b rel.1)
    have none_ : ∀ (a : layer.Arrival Ab Rf) (x : Bl), (Ev.offered x : Ev Bl Ab Rq Ur Rd Rf Q A N) ∉
        (.below b :: answer a) := by intro a x there; cases a <;> simp [answer] at there
    obtain ⟨a, s', ran, hands, ⟨es, after, at_, on, held, refused⟩ | ⟨done, owes, control, es, after, left, at_, on⟩⟩ :=
      taken
    · refine ⟨a, s', ran, hands, .inl ⟨es, fun open_ => ⟨after open_, rel.2.append (none_ a)⟩, at_, on,
        fun is => heldThen_with (held is) (rel.2.append (by simp)), fun x is why holds => ?_⟩⟩
      obtain ⟨s'', es', ran', after', at', on'⟩ := refused x is why holds
      exact ⟨s'', es', ran', ⟨after', (rel.2.append (none_ a)).append (by simp)⟩, at', on'⟩
    · exact ⟨a, s', ran, hands, .inr ⟨done, owes, control, es, ⟨after, left rel.2⟩, at_, on⟩⟩
  call now q adm rel := by
    obtain ⟨x, s', es, ran, after, at_, on⟩ := meets.call now q adm rel.1
    exact ⟨x, s', es, ran, ⟨after, rel.2.append (by intro _ mem; simp at mem)⟩, at_, on⟩
  pull now rel := by
    obtain ⟨p, s', es, ran, after, at_, on, ref⟩ := meets.pull now rel.1
    refine ⟨p, s', es, ran, ⟨after, rel.2.append (by intro _ there; cases p <;> simp [pulled] at there)⟩, at_, on, fun x up why back => ?_⟩
    obtain ⟨s'', es', refused, after', at', on'⟩ := ref x up why back
    exact ⟨s'', es', refused, ⟨after', by
      have h1 := rel.2.append (more := es ++ es') (added := [.up (.record x), .above (.refusal why)])
        (by intro _ mem; simp at mem)
      simpa [List.append_assoc] using h1⟩, at', on'⟩
  header rq rel := by
    obtain ⟨o, prepared, ran, after, again, answered, later, never⟩ := meets.header rq rel.1
    refine ⟨o, prepared, ran, ⟨after, rel.2⟩, again, fun hd given => ?_, later, fun f given now => ?_⟩
    · obtain ⟨len, least, wrap, ref⟩ := answered hd given
      refine ⟨len, least, fun now out fits sized => ?_, fun f selected => ?_⟩
      · obtain ⟨s', out', es, wrapped, same, kept, padded, after', at_, on⟩ := wrap now out fits sized
        exact ⟨s', out', es, wrapped, same, kept, padded,
          ⟨after', rel.2.append (by intro _ mem; simp at mem)⟩, at_, on⟩
      · obtain ⟨g, refused, each⟩ := ref f selected
        refine ⟨g, refused, fun now => ?_⟩
        obtain ⟨es, after', at_, on⟩ := each now
        exact ⟨es, ⟨after', rel.2.append (by intro _ mem; simp at mem)⟩, at_, on⟩
    · obtain ⟨es, after', at_, on⟩ := never f given now
      exact ⟨es, ⟨after', rel.2.append (by intro _ mem; simp at mem)⟩, at_, on⟩
  want now rq rel := by
    obtain ⟨s', es, ran, after, at_, on⟩ := meets.want now rq rel.1
    exact ⟨s', es, ran, ⟨after, rel.2.append_log⟩, at_, on⟩
  prepare now rel := by
    obtain ⟨o, s', es, ran, after, at_, answered, quiet⟩ := meets.prepare now rel.1
    refine ⟨o, s', es, ran, ⟨after, rel.2.append_log⟩, at_, fun hd given => ?_, quiet⟩
    obtain ⟨len, sized, on, emit, unsent, deferred⟩ := answered hd given
    refine ⟨len, sized, on, fun out room => ?_, fun f => ?_, ?_⟩
    · obtain ⟨s'', out', es', emitted, length, after', at', on'⟩ := emit out room
      exact ⟨s'', out', es', emitted, length,
        ⟨after', (rel.2.append_log (more := es)).append (by intro _ mem; simp at mem)⟩, at', on'⟩
    · obtain ⟨s'', es', dropped, after', at', on'⟩ := unsent f
      exact ⟨s'', es', dropped,
        ⟨after', (rel.2.append_log (more := es)).append (by intro _ mem; simp at mem)⟩, at', on'⟩
    · obtain ⟨s'', es', marked, ⟨after', deferral⟩, at', on'⟩ := deferred
      exact ⟨s'', es', marked,
        ⟨⟨after', (rel.2.append_log (more := es)).append (by intro _ mem; simp at mem)⟩, deferral⟩, at', on'⟩
  unblocked rel := by
    obtain ⟨s', ran, after⟩ := meets.unblocked rel.1
    exact ⟨s', ran, after, rel.2⟩
  wake rel := meets.wake rel.1
  progress := by
    obtain ⟨rank, burst, taken, nothing, none_, wakes, emits, unsents⟩ := meets.progress
    exact ⟨rank, burst, fun now s' rel => taken now s' rel.1, fun now s' rel => nothing now s' rel.1,
      fun now s' rel => none_ now s' rel.1, fun now s' s'' w rel => wakes now s' s'' w rel.1,
      fun now hd s' out s'' out' rel => emits now hd s' out s'' out' rel.1,
      fun now hd s' f s'' rel => unsents now hd s' f s'' rel.1⟩

end Lift

end StackAccept
