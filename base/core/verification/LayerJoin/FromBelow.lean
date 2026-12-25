module
public import LayerJoin.Recorded
public import LayerJoin.ChainOutput
@[expose] public section

/-! # What came from below, kept as a fact of the join

In a stack nested right, `Chain l₁ (Chain l₂ (Pair u₁ u₂))`, the inner join
hands the network layer's records to the transports without seeing the
layer below it. A transport that states its arrivals only for records with
evidence (`MeetsRfc.arrivalEvidence`) may need a fact the network layer
gets only from below: TCP's IPv6 datagram on a device of IP MTU 0 or at
least 1280 (RFC 8200 §5) holds because the link hands IPv6 up only then.

`FromBelow P h`: every record taken or offered from below in `h` is one `P`
holds of. A lawful layer, its answers to refusals and its held units keep
`FromBelow P` when every record it is given has `P` (`Lawful.fromBelow`,
`Answers.fromBelow`, `HeldOn.fromBelow`), and so do the lower half of a
join's lessons (`HeldLessons.fromBelow`, `JoinLessons.fromBelow`). The
unlessoned history has the same records from below (`fromBelow_unlesson`). -/

open Aeneas Aeneas.Std Result
open fictionet_core

namespace Machines
namespace Calls

variable {S Bl Ab Rq Rd Rf Ur Q A N K : Type}

/-- An event that takes or offers a record from below holds `P` of it. -/
def belowOk (P : Bl → Prop) : Ev Bl Ab Rq Ur Rd Rf Q A N → Prop
  | .below b => P b
  | .offered b => P b
  | _ => True

/-- Every record taken or offered from below in `h` is one `P` holds of. -/
def FromBelow (P : Bl → Prop) (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) : Prop :=
  ∀ e ∈ h, belowOk P e

section Lists

variable {P : Bl → Prop}

theorem FromBelow.arrivals {h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} (all : FromBelow P h) :
    ∀ b ∈ arrivals h, P b := by
  intro b here
  obtain ⟨e, there, same⟩ := List.mem_filterMap.mp here
  have one := all e there
  cases e <;> simp_all [Ev.asArrival, belowOk]

@[simp] theorem fromBelow_nil : FromBelow P ([] : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) := by
  simp [FromBelow]

@[simp] theorem fromBelow_append (h h' : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) :
    FromBelow P (h ++ h') ↔ FromBelow P h ∧ FromBelow P h' := by
  simp [FromBelow, or_imp, forall_and]

@[simp] theorem fromBelow_cons (e : Ev Bl Ab Rq Ur Rd Rf Q A N) (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) :
    FromBelow P (e :: h) ↔ belowOk P e ∧ FromBelow P h := by
  simp [FromBelow]

@[simp] theorem belowOk_below (b : Bl) :
    belowOk P (.below b : Ev Bl Ab Rq Ur Rd Rf Q A N) ↔ P b := Iff.rfl
@[simp] theorem belowOk_offered (b : Bl) :
    belowOk P (.offered b : Ev Bl Ab Rq Ur Rd Rf Q A N) ↔ P b := Iff.rfl
@[simp] theorem belowOk_unsent (f : N) : belowOk P (.unsent f : Ev Bl Ab Rq Ur Rd Rf Q A N) := trivial
@[simp] theorem belowOk_up (t : Told Ab A N) : belowOk P (.up t : Ev Bl Ab Rq Ur Rd Rf Q A N) := trivial
@[simp] theorem belowOk_above (w : Asked Rq Ur Q) :
    belowOk P (.above w : Ev Bl Ab Rq Ur Rd Rf Q A N) := trivial
@[simp] theorem belowOk_down (d : Item Rd Rf) : belowOk P (.down d : Ev Bl Ab Rq Ur Rd Rf Q A N) := trivial
@[simp] theorem belowOk_deferred (t : Nat) :
    belowOk P (.deferred t : Ev Bl Ab Rq Ur Rd Rf Q A N) := trivial
@[simp] theorem belowOk_lost (t : Told Ab A N) : belowOk P (.lost t : Ev Bl Ab Rq Ur Rd Rf Q A N) := trivial
@[simp] theorem belowOk_released : belowOk P (.released : Ev Bl Ab Rq Ur Rd Rf Q A N) := trivial

@[simp] theorem fromBelow_answer (a : layer.Arrival Ab Rf) :
    FromBelow P (answer a : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) := by
  cases a <;> simp [answer]

@[simp] theorem fromBelow_pulled (p : layer.Pulled Ab) :
    FromBelow P (pulled p : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) := by
  cases p <;> simp [pulled]

@[simp] theorem fromBelow_lost (ls : List (Told Ab A N)) :
    FromBelow P (ls.map (Ev.lost (Bl := Bl) (Rq := Rq) (Ur := Ur) (Rd := Rd) (Rf := Rf) (Q := Q))) := by
  simp [FromBelow]

@[simp] theorem fromBelow_replicate_deferred (k now : Nat) :
    FromBelow P (List.replicate k (Ev.deferred now : Ev Bl Ab Rq Ur Rd Rf Q A N)) := by
  simp [FromBelow, List.mem_replicate]

/-- With `P` true of every record, every history comes from below. -/
@[simp] theorem fromBelow_true (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) :
    FromBelow (fun _ => True) h := by
  intro e _; cases e <;> trivial

/-- Taking the lesson events out keeps the records from below. -/
@[simp] theorem fromBelow_unlesson (ci : Q → Bool) (ai : A → Bool) (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) :
    FromBelow P (unlesson ci ai h) ↔ FromBelow P h := by
  simp only [FromBelow, unlesson, List.mem_filter]
  constructor
  · intro H e he
    by_cases hl : lessonEv ci ai e = true
    · cases e with
      | above w => cases w <;> trivial
      | up t => trivial
      | _ => simp [lessonEv] at hl
    · exact H e ⟨he, by simpa using hl⟩
  · rintro H e ⟨he, -⟩
    exact H e he

end Lists

variable {m : layer.Takes S Bl Ab Rf Ur Rq Rd N K} {backUp : Ur → Ab → Prop}
  {Inv Inv' : S → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop} {P : Bl → Prop}

/-- A held unit goes on as `HeldOn` says for any weaker invariant. -/
theorem HeldOn.mono {s : S} {h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} {now : U64}
    (imp : ∀ s h, Inv s h → Inv' s h) (k : HeldOn m backUp Inv s h now) :
    HeldOn m backUp Inv' s h now where
  drop := by
    obtain ⟨s', e, i⟩ := k.drop
    exact ⟨s', e, imp _ _ i⟩
  held := by
    obtain ⟨o, e, ko⟩ := k.held
    refine ⟨o, e, fun x hx => ?_⟩
    obtain ⟨⟨s', e', i⟩, kr⟩ := ko x hx
    refine ⟨⟨s', e', imp _ _ i⟩, fun why hw => ?_⟩
    obtain ⟨k', ek, s'', er, i'⟩ := kr why hw
    exact ⟨k', ek, s'', er, imp _ _ i'⟩

/-- A held unit's release, taking nothing from below, keeps what came from below. -/
theorem HeldOn.fromBelow {s : S} {h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} {now : U64}
    (k : HeldOn m backUp Inv s h now) (fb : FromBelow P h) :
    HeldOn m backUp (fun s h => Inv s h ∧ FromBelow P h) s h now where
  drop := by
    obtain ⟨s', e, i⟩ := k.drop
    exact ⟨s', e, i, by simp [fb]⟩
  held := by
    obtain ⟨o, e, ko⟩ := k.held
    refine ⟨o, e, fun x hx => ?_⟩
    obtain ⟨⟨s', e', i⟩, kr⟩ := ko x hx
    refine ⟨⟨s', e', i, by simp [fb]⟩, fun why hw => ?_⟩
    obtain ⟨k', ek, s'', er, i'⟩ := kr why hw
    exact ⟨k', ek, s'', er, i', by simp [fb]⟩

/-- **A lawful layer keeps what came from below** when every record it is
given has `P`: its arrival takes the record it is given, and no other call
takes or offers a record from below. -/
theorem Lawful.fromBelow {api : Api S Q A} {bound : Nat} {back : Rf → Bl → Prop}
    {sized : Rq → Nat → Prop} {sizedDown : Rd → Nat → Prop} {okT : U64 → Prop}
    {inside : S → U64 → Prop} {okL : Bl → Prop}
    (hl : Lawful m api bound back backUp Inv sized sizedDown okT inside okL) :
    Lawful m api bound back backUp (fun s h => Inv s h ∧ FromBelow P h) sized sizedDown okT inside
      (fun b => okL b ∧ P b) where
  arrive := by
    rintro s h now ht b ⟨okb, pb⟩ ⟨i, fb⟩
    obtain ⟨a, s', e, hb, k⟩ := hl.arrive now ht b okb i
    refine ⟨a, s', e, hb, ?_⟩
    rcases k with ⟨ls, j, hk⟩ | ⟨rfl, j⟩
    · refine Or.inl ⟨ls, fun hne => ⟨j hne, by simp [fb, pb]⟩, fun ha => ?_⟩
      exact (hk ha).fromBelow (by simp [fb, pb])
    · exact Or.inr ⟨rfl, j, by simp [fb, pb]⟩
  pull := by
    rintro s h now ht ⟨i, fb⟩
    obtain ⟨p, s', e, i'⟩ := hl.pull now ht i
    exact ⟨p, s', e, i', by simp [fb]⟩
  call := by
    rintro s h now ht q ha ⟨i, fb⟩
    obtain ⟨x, s', e, i'⟩ := hl.call now ht q ha i
    exact ⟨x, s', e, i', by simp [fb]⟩
  header := by
    rintro s h rq ⟨i, fb⟩
    obtain ⟨o, prepared, e, i', e', k, kn⟩ := hl.header rq i
    refine ⟨o, prepared, e, ⟨i', fb⟩, e', fun hd ho => ?_,
      fun f hf now ht => ⟨kn f hf now ht, by simp [fb]⟩⟩
    obtain ⟨b1, b2, wrap, refusal⟩ := k hd ho
    refine ⟨b1, b2, fun now ht out hlen hsz => ?_, fun f sel => ?_⟩
    · obtain ⟨s', out', ew, l1, l2, sz, i''⟩ := wrap now ht out hlen hsz
      exact ⟨s', out', ew, l1, l2, sz, i'', by simp [fb]⟩
    · obtain ⟨g, eg, kg⟩ := refusal f sel
      exact ⟨g, eg, fun now ht => ⟨kg now ht, by simp [fb]⟩⟩
  want := by
    rintro s h now ht rq ⟨i, fb⟩
    obtain ⟨s', e, i'⟩ := hl.want now ht rq i
    exact ⟨s', e, i', fb⟩
  prepare := by
    rintro s h now ht ⟨i, fb⟩
    obtain ⟨o, s', h', e, g, i', k⟩ := hl.prepare now ht i
    have fb' : FromBelow P h' := by
      obtain ⟨n, rfl, -⟩ := g
      simp [fb]
    refine ⟨o, s', h', e, g, ⟨i', fb'⟩, fun hd ho => ?_⟩
    obtain ⟨b1, sz, emit, unsent, deferred⟩ := k hd ho
    refine ⟨b1, sz, fun out hl' => ?_, fun f => ?_, ?_⟩
    · obtain ⟨s'', out', ee, l, i''⟩ := emit out hl'
      exact ⟨s'', out', ee, l, i'', by simp [fb']⟩
    · obtain ⟨s'', eu, i''⟩ := unsent f
      exact ⟨s'', eu, i'', by simp [fb']⟩
    · obtain ⟨s'', ed, i''⟩ := deferred
      exact ⟨s'', ed, i'', by simp [fb']⟩
  unblocked := by
    rintro s h ⟨i, fb⟩
    obtain ⟨s', e, i'⟩ := hl.unblocked i
    exact ⟨s', e, i', fb⟩
  wake := by
    rintro s h ⟨i, -⟩
    exact hl.wake i

/-- A refusal from above of what a layer handed up keeps what came from
below, the record it was given having `P`. -/
theorem Answers.fromBelow {okT : U64 → Prop} {okL : Bl → Prop} (ha : Answers m backUp Inv okT okL) :
    Answers m backUp (fun s h => Inv s h ∧ FromBelow P h) okT (fun b => okL b ∧ P b) where
  refused := by
    rintro s h s' now ht b x why ⟨okb, pb⟩ ⟨i, fb⟩ e hw
    obtain ⟨s'', er, i'⟩ := ha.refused now ht b x why okb i e hw
    exact ⟨s'', er, i', by simp [fb, pb]⟩
  pulled := by
    rintro s h s' now ht x why ⟨i, fb⟩ e hw
    obtain ⟨s'', er, i'⟩ := ha.pulled now ht x why i e hw
    exact ⟨s'', er, i', by simp [fb]⟩

section Lessons

variable {L U Bl Ab Ab' Rq Rq' Rd Rf Ur Ur' Q A Q' A' N KL KU Lesson : Type}
  {lo : layer.Takes L Bl Ab Rf Ur Rq Rd N KL} {up : layer.Takes U Ab Ab' Ur Ur' Rq' Rq N KU}
  {tells : layer.Told L Lesson} {learns : layer.Learns U Lesson}
  {I₁ : L → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
  {I₂ : U → List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N) → Prop}
  {backM : Ur → Ab → Prop} {backU : Ur' → Ab' → Prop} {okT : U64 → Prop} {valid : Lesson → Prop}
  {P : Bl → Prop}

/-- The lower layer's half of a join's lessons keeps what came from below:
telling it a lesson, or releasing its held unit, takes nothing from below. -/
theorem HeldLessons.fromBelow (lessons : HeldLessons lo up tells learns I₁ I₂ backM backU okT valid) :
    HeldLessons lo up tells learns (fun s h => I₁ s h ∧ FromBelow P h) I₂ backM backU okT valid where
  learned := lessons.learned
  told := by
    rintro l h now x hok ⟨i, fb⟩ hv
    obtain ⟨l', e, i'⟩ := lessons.told hok i hv
    exact ⟨l', e, i', fb⟩
  release := by
    rintro l l' h h' now x k hok held e ⟨i, fb⟩ hv
    obtain ⟨l₁, l₂, et, er, i'⟩ := lessons.release hok (held.mono fun _ _ j => j.1) e i hv
    exact ⟨l₁, l₂, et, er, i', fb⟩
  held := lessons.held

/-- `HeldLessons.fromBelow` with the upper layer's `compat`. -/
theorem JoinLessons.fromBelow (lessons : JoinLessons lo up tells learns I₁ I₂ backM backU okT valid) :
    JoinLessons lo up tells learns (fun s h => I₁ s h ∧ FromBelow P h) I₂ backM backU okT valid :=
  ⟨lessons.toHeldLessons.fromBelow, lessons.compat⟩

/-- The upper layer's half: giving its lesson takes nothing from below. -/
theorem JoinLessons.upperFromBelow {P : Ab → Prop}
    (lessons : JoinLessons lo up tells learns I₁ I₂ backM backU okT valid) :
    JoinLessons lo up tells learns I₁ (fun s h => I₂ s h ∧ FromBelow P h) backM backU okT valid where
  learned := fun ⟨i, fb⟩ => by
    obtain ⟨o, u', e, i', good⟩ := lessons.learned i
    exact ⟨o, u', e, ⟨i', fb⟩, good⟩
  told := lessons.told
  release := lessons.release
  held := fun hok k => by
    obtain ⟨-, -, -, fb⟩ := k.drop
    obtain ⟨o, u', e, k', good⟩ := lessons.held hok (k.mono fun _ _ j => j.1)
    exact ⟨o, u', e, k'.fromBelow ((fromBelow_append _ _).mp fb).1, good⟩
  compat := fun hok e r ⟨i, fb⟩ => by
    obtain ⟨v', e', i'⟩ := lessons.compat hok e r i
    exact ⟨v', e', i', fb⟩

end Lessons

end Calls
end Machines

#print axioms Machines.Calls.fromBelow_unlesson
#print axioms Machines.Calls.Lawful.fromBelow
#print axioms Machines.Calls.Answers.fromBelow
#print axioms Machines.Calls.JoinLessons.fromBelow
