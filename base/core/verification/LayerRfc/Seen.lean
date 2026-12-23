import LayerRfc

/-! # `MeetsRfc` of a layer seen through a map of its state

`MeetsRfc.seen`: a layer meets its RFC spec on the states `view` takes to states it meets the spec on,
when every call does on a state what it does on its view (`Seen`). The state can hold more than the
view: a policy only `arrive` reads, whose reading the arrivals of `fits` do not feel. -/

open Aeneas Aeneas.Std Result
open fictionet_core

set_option autoImplicit false

namespace Machines
namespace Calls

variable {S Bl Ab Rq Rd Rf Ur N K E B U W D Q A : Type}

/-- Every call of `m` from a state `Of` holds of does what it does from the state `view` shows, and its
state is one `Of` holds of. `Of` and the view fix the state. -/
structure Seen (m : layer.Takes S Bl Ab Rf Ur Rq Rd N K) (view : S → S) (Of : S → Prop)
    (fits : Bl → Prop) : Prop where
  same : ∀ {a b}, Of a → Of b → view a = view b → a = b
  arrive : ∀ {s x now b a}, Of s → fits b → m.arrive (view s) now b = ok (a, x) →
    ∃ s', m.arrive s now b = ok (a, s') ∧ view s' = x ∧ Of s'
  refused : ∀ {s x now why}, Of s → m.refused (view s) now why = ok x →
    ∃ s', m.refused s now why = ok s' ∧ view s' = x ∧ Of s'
  held : ∀ s, m.held (view s) = m.held s
  held_refused : ∀ s why, m.held_refused (view s) why = m.held_refused s why
  release : ∀ {s x now k}, Of s → m.HoldsInst.release (view s) now k = ok x →
    ∃ s', m.HoldsInst.release s now k = ok s' ∧ view s' = x ∧ Of s'
  pull : ∀ {s x now p}, Of s → m.pull (view s) now = ok (p, x) →
    ∃ s', m.pull s now = ok (p, s') ∧ view s' = x ∧ Of s'
  header : ∀ {s x rq o}, Of s → m.LayerInst.header (view s) rq = ok (o, x) →
    ∃ s', m.LayerInst.header s rq = ok (o, s') ∧ view s' = x ∧ Of s'
  forward_refusal : ∀ s why, m.LayerInst.forward_refusal (view s) why = m.LayerInst.forward_refusal s why
  forward_prepared_refusal : ∀ s why len, m.LayerInst.forward_prepared_refusal (view s) why len =
    m.LayerInst.forward_prepared_refusal s why len
  wrap : ∀ {s x now rq out out'}, Of s → m.LayerInst.wrap (view s) now rq out = ok (x, out') →
    ∃ s', m.LayerInst.wrap s now rq out = ok (s', out') ∧ view s' = x ∧ Of s'
  want : ∀ {s x now rq}, Of s → m.LayerInst.want (view s) now rq = ok x →
    ∃ s', m.LayerInst.want s now rq = ok s' ∧ view s' = x ∧ Of s'
  prepare : ∀ {s x now o}, Of s → m.LayerInst.prepare (view s) now = ok (o, x) →
    ∃ s', m.LayerInst.prepare s now = ok (o, s') ∧ view s' = x ∧ Of s'
  emit : ∀ {s x now out out'}, Of s → m.LayerInst.emit (view s) now out = ok (x, out') →
    ∃ s', m.LayerInst.emit s now out = ok (s', out') ∧ view s' = x ∧ Of s'
  unsent : ∀ {s x now why}, Of s → m.LayerInst.unsent (view s) now why = ok x →
    ∃ s', m.LayerInst.unsent s now why = ok s' ∧ view s' = x ∧ Of s'
  deferred : ∀ {s x now}, Of s → m.LayerInst.deferred (view s) now = ok x →
    ∃ s', m.LayerInst.deferred s now = ok s' ∧ view s' = x ∧ Of s'
  unblocked : ∀ {s x}, Of s → m.LayerInst.unblocked (view s) = ok x →
    ∃ s', m.LayerInst.unblocked s = ok s' ∧ view s' = x ∧ Of s'
  wake : ∀ s, m.LayerInst.wake (view s) = m.LayerInst.wake s
  pull_seen : ∀ {s s' now p}, m.pull s now = ok (p, s') → m.pull (view s) now = ok (p, view s')
  header_seen : ∀ {s s' rq o}, m.LayerInst.header s rq = ok (o, s') →
    m.LayerInst.header (view s) rq = ok (o, view s')
  want_seen : ∀ {s s' now rq}, m.LayerInst.want s now rq = ok s' →
    m.LayerInst.want (view s) now rq = ok (view s')
  prepare_seen : ∀ {s s' now o}, m.LayerInst.prepare s now = ok (o, s') →
    m.LayerInst.prepare (view s) now = ok (o, view s')
  emit_seen : ∀ {s s' now out out'}, m.LayerInst.emit s now out = ok (s', out') →
    m.LayerInst.emit (view s) now out = ok (view s', out')
  unsent_seen : ∀ {s s' now why}, m.LayerInst.unsent s now why = ok s' →
    m.LayerInst.unsent (view s) now why = ok (view s')

section Views

variable {m : layer.Takes S Bl Ab Rf Ur Rq Rd N K} {view : S → S} {Of : S → Prop} {fits : Bl → Prop}
  {r : Rfc E B U W D}
  {rd : Reading B U W D (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)}
  {backUp : Ur → Ab → Prop} {Rel : S → List E → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}

theorem Seen.owes (seen : Seen m view Of fits) {s : S} {now : U64} (of : Of s)
    (owes : OwesPrepare m (view s) now) : OwesPrepare m s now := by
  obtain ⟨header, _, ran⟩ := owes
  obtain ⟨s', own, -⟩ := seen.prepare of ran
  exact ⟨header, s', own⟩

theorem Seen.heldBack (seen : Seen m view Of fits) {s : S} {now : U64} (of : Of s)
    (held : HeldBack m (view s) now) : HeldBack m s now := by
  obtain ⟨_, ran, owes⟩ := held
  obtain ⟨s', own, rfl, of'⟩ := seen.unblocked of ran
  exact ⟨s', own, seen.owes of' owes⟩

theorem Seen.busy (seen : Seen m view Of fits) {s : S} {now : U64} (of : Of s)
    (busy : Busy m (view s) now) : Busy m s now := by
  rcases busy with wake | owes
  · rw [seen.wake] at wake
    exact .inl wake
  · exact .inr (seen.owes of owes)

theorem Seen.quietEnd (seen : Seen m view Of fits) {allow : Bool} {s : S} {finished : Prop} (of : Of s)
    (quiet : QuietEnd allow m (view s) finished) : QuietEnd allow m s finished := by
  cases allow with
  | false => exact quiet
  | true =>
    refine Or.imp_right ?_ quiet
    rintro ⟨_, wake, ran, wakes, some_⟩
    obtain ⟨s', own, rfl, -⟩ := seen.unblocked of ran
    exact ⟨s', wake, own, (seen.wake s').symm.trans wakes, some_⟩

theorem Seen.heldThen (seen : Seen m view Of fits) {s : S} {l : List E}
    {h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} {now : U64} (of : Of s)
    (held : HeldThen m r backUp Rel (view s) l h now) :
    HeldThen m r backUp (fun s l h => Rel (view s) l h ∧ Of s) s l h now := by
  obtain ⟨⟨_, es, ran, rel, at_, on⟩, ⟨o, answered, taken⟩⟩ := held
  obtain ⟨s', own, rfl, of'⟩ := seen.release of ran
  refine ⟨⟨s', es, own, ⟨rel, of'⟩, at_, on⟩, ⟨o, (seen.held s).symm.trans answered, fun x eq => ?_⟩⟩
  obtain ⟨⟨_, es, ran, rel, at_, on⟩, refusals⟩ := taken x eq
  obtain ⟨s', own, rfl, of'⟩ := seen.release of ran
  refine ⟨⟨s', es, own, ⟨rel, of'⟩, at_, on⟩, fun why why_ => ?_⟩
  obtain ⟨k, answered, _, es, ran, rel, at_, on⟩ := refusals why why_
  obtain ⟨s', own, rfl, of'⟩ := seen.release of ran
  exact ⟨k, (seen.held_refused s why).symm.trans answered, s', es, own, ⟨rel, of'⟩, at_, on⟩

/-- **`MeetsRfc` of a layer seen through `view`**, at the arrivals of `fits`, with no call of an API. -/
theorem MeetsRfc.seen {api api' : Api S Q A} {bound : Nat} {back : Rf → Bl → Prop}
    {sized : Rq → Nat → Prop} {sizedDown : Rd → Nat → Prop} {allow : Bool}
    (meets : MeetsRfc m api r rd bound back backUp Rel sized sizedDown allow)
    (seen : Seen m view Of fits) (closed : ∀ s q, ¬ api'.admits s q) :
    MeetsRfc m api' r rd bound back backUp (fun s l h => Rel (view s) l h ∧ Of s) sized sizedDown allow
      (some fits) where
  kept := fun rel => meets.kept rel.1
  arrive := by
    rintro s l h now b ⟨rel, of⟩ fit
    obtain ⟨a, _, ran, hands, rest⟩ := meets.arrive now b rel
    obtain ⟨s', own, rfl, of'⟩ := seen.arrive of fit ran
    refine ⟨a, s', own, hands, ?_⟩
    rcases rest with ⟨es, related, at_, on, held, up⟩ | ⟨done, owes, control, es, related, at_, on⟩
    · refine .inl ⟨es, fun ne => ⟨related ne, of'⟩, at_, on, fun eq => seen.heldThen of' (held eq), ?_⟩
      intro x eq why why_
      obtain ⟨_, es', ran, related, at_, on⟩ := up x eq why why_
      obtain ⟨s'', own, rfl, of''⟩ := seen.refused of' ran
      exact ⟨s'', es', own, ⟨related, of''⟩, at_, on⟩
    · exact .inr ⟨done, owes.imp (seen.owes of) (seen.heldBack of), control, es, ⟨related, of'⟩, at_, on⟩
  call := fun _ q admitted _ => absurd admitted (closed _ q)
  pull := by
    rintro s l h now ⟨rel, of⟩
    obtain ⟨p, _, es, ran, related, at_, on, up⟩ := meets.pull now rel
    obtain ⟨s', own, rfl, of'⟩ := seen.pull of ran
    refine ⟨p, s', es, own, ⟨related, of'⟩, at_, on, fun x eq why why_ => ?_⟩
    obtain ⟨_, es', ran, related, at_, on⟩ := up x eq why why_
    obtain ⟨s'', own, rfl, of''⟩ := seen.refused of' ran
    exact ⟨s'', es', own, ⟨related, of''⟩, at_, on⟩
  header := by
    rintro s l h rq ⟨rel, of⟩
    obtain ⟨o, _, ran, related, stable, ready, later, never⟩ := meets.header rq rel
    obtain ⟨prepared, own, rfl, of'⟩ := seen.header of ran
    have again : m.LayerInst.header prepared rq = ok (o, prepared) := by
      obtain ⟨s'', own, eq, of''⟩ := seen.header of' stable
      rw [own, seen.same of'' of' eq]
    refine ⟨o, prepared, own, ⟨related, of'⟩, again, fun hd eq => ?_, fun eq now s' wants from_ => ?_,
      fun f eq now => ?_⟩
    · obtain ⟨len, least, wraps, unsends⟩ := ready hd eq
      refine ⟨len, least, fun now out room size => ?_, fun f selected => ?_⟩
      · obtain ⟨_, out', es, ran, length, tail, down, related, at_, on⟩ := wraps now out room size
        obtain ⟨s'', own, rfl, of''⟩ := seen.wrap of' ran
        exact ⟨s'', out', es, own, length, tail, down, ⟨related, of''⟩, at_, on⟩
      · obtain ⟨g, forwarded, unsent⟩ := unsends f selected
        refine ⟨g, ?_, fun now => ?_⟩
        · unfold headerRefusal at forwarded ⊢
          rw [seen.forward_refusal, seen.forward_prepared_refusal] at forwarded
          exact forwarded
        · obtain ⟨es, related, at_, on⟩ := unsent now
          exact ⟨es, ⟨related, of'⟩, at_, on⟩
    · have wanted := seen.want_seen wants
      have of'' : Of s' := by
        obtain ⟨other, own, -, of''⟩ := seen.want of' wanted
        exact (Result.ok_injective (wants.symm.trans own)) ▸ of''
      obtain ⟨busy, wakes⟩ := later eq now _ wanted (from_.imp
        (fun ⟨s₀, ran⟩ => ⟨view s₀, seen.prepare_seen ran⟩)
        (fun ⟨waiting, ran⟩ => ⟨view waiting, seen.header_seen ran⟩))
      refine ⟨seen.busy of'' busy, fun s'' ran => ?_⟩
      obtain ⟨wake, wakes, some_⟩ := wakes _ (seen.prepare_seen ran)
      exact ⟨wake, (seen.wake s'').symm.trans wakes, some_⟩
    · obtain ⟨es, related, at_, on⟩ := never f eq now
      exact ⟨es, ⟨related, of'⟩, at_, on⟩
  want := by
    rintro s l h now rq ⟨rel, of⟩
    obtain ⟨_, es, ran, related, at_, on⟩ := meets.want now rq rel
    obtain ⟨s', own, rfl, of'⟩ := seen.want of ran
    exact ⟨s', es, own, ⟨related, of'⟩, at_, on⟩
  prepare := by
    rintro s l h now ⟨rel, of⟩
    obtain ⟨o, _, es, ran, related, at_, owed, quiet⟩ := meets.prepare now rel
    obtain ⟨s', own, rfl, of'⟩ := seen.prepare of ran
    refine ⟨o, s', es, own, ⟨related, of'⟩, at_, fun hd eq => ?_, fun eq => ?_⟩
    · obtain ⟨len, down, on, emits, unsents, ⟨_, es', ran, ⟨related, defers⟩, at', on'⟩⟩ := owed hd eq
      obtain ⟨sd, own, rfl, ofd⟩ := seen.deferred of' ran
      refine ⟨len, down, on, fun out size => ?_, fun f => ?_,
        ⟨sd, es', own, ⟨⟨related, ofd⟩, defers⟩, at', on'⟩⟩
      · obtain ⟨_, out', es', ran, length, related, at_, on⟩ := emits out size
        obtain ⟨s'', own, rfl, of''⟩ := seen.emit of' ran
        exact ⟨s'', out', es', own, length, ⟨related, of''⟩, at_, on⟩
      · obtain ⟨_, es', ran, related, at_, on⟩ := unsents f
        obtain ⟨s'', own, rfl, of''⟩ := seen.unsent of' ran
        exact ⟨s'', es', own, ⟨related, of''⟩, at_, on⟩
    · obtain ⟨on, rest⟩ := quiet eq
      refine ⟨on, fun ⟨s'', ran⟩ => ?_⟩
      obtain ⟨due, ends⟩ := rest ⟨view s'', seen.pull_seen ran⟩
      exact ⟨fun w wakes => due w ((seen.wake s').trans wakes),
        fun w wakes last able => seen.quietEnd of' (ends w ((seen.wake s').trans wakes) last able)⟩
  unblocked := by
    rintro s l h ⟨rel, of⟩
    obtain ⟨_, ran, related⟩ := meets.unblocked rel
    obtain ⟨s', own, rfl, of'⟩ := seen.unblocked of ran
    exact ⟨s', own, related, of'⟩
  wake := by
    rintro s l h ⟨rel, _⟩
    obtain ⟨w, wakes, early⟩ := meets.wake rel
    exact ⟨w, (seen.wake s).symm.trans wakes, early⟩
  progress := by
    obtain ⟨rank, burst, taken, nothing, none_, wakes, emits, unsents⟩ := meets.progress
    refine ⟨fun s => rank (view s), fun s => burst (view s),
      fun now s' rel ran => taken now _ rel.1 (seen.pull_seen ran),
      fun now s' rel ran => nothing now _ rel.1 (seen.pull_seen ran),
      fun now s' rel ran => none_ now _ rel.1 (seen.prepare_seen ran),
      fun now s' s'' w rel ran pulled wake some_ early => ?_,
      fun now hd s' out s'' out' rel ran length sent =>
        emits now hd _ out _ out' rel.1 (seen.prepare_seen ran) length (seen.emit_seen sent),
      fun now hd s' f s'' rel ran dropped =>
        unsents now hd _ f _ rel.1 (seen.prepare_seen ran) (seen.unsent_seen dropped)⟩
    have prepared := seen.prepare_seen ran
    have of' : Of s' := by
      obtain ⟨other, again, -, of'⟩ := seen.prepare rel.2 prepared
      exact (Prod.mk.inj (Result.ok_injective (ran.symm.trans again))).2 ▸ of'
    obtain ⟨future, o, _, again, outcome⟩ := wakes now _ _ w rel.1 prepared (seen.pull_seen pulled)
      ((seen.wake s').trans wake) some_ early
    obtain ⟨s3, own, rfl, of3⟩ := seen.prepare of' again
    refine ⟨future, o, s3, own, ?_⟩
    rcases outcome with out | ⟨x, _, up⟩ | ⟨w'', _, wake'', last, quiet⟩ | less
    · exact .inl out
    · obtain ⟨s4, own, -⟩ := seen.pull of3 up
      exact .inr (.inl ⟨x, s4, own⟩)
    · obtain ⟨s4, quiet, -⟩ := seen.pull of3 quiet
      exact .inr (.inr (.inl ⟨w'', s4, (seen.wake s3).symm.trans wake'', last, quiet⟩))
    · exact .inr (.inr (.inr less))

end Views

#print axioms MeetsRfc.seen

end Calls
end Machines
