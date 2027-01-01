module
public import LayerJoin.ChainIngress
import all FictionetCore.Groups.layer_Chain_Insts_Fictionet_coreLayerTold_told
@[expose] public section

/-! # A lesson crossing a join, recorded as the call it is

A layer below a join is told what the layer above learned (`layer.teach`,
`Told::told`). When telling it changes what the layer below may later do
(IP lowers a path MTU estimate when told `TooBig`), the layer's own RFC
spec allows that only on a recorded event: the told lesson is the layer's
API call (IP's `pathTooBig`), and the layer's relation holds after it only
with the call and its answer appended to what crossed it
(`IpLayerTop.ip_told_as_call`).

The join itself carries no such call: what crossed the join's sides, and
the records the two parts passed each other (`Linked`), are unchanged by a
lesson. So the join relates the layer below by its own invariant on what
crossed it with the lesson events taken out (`Unlessoned`): `unlesson ci ai`
drops the API calls `ci` picks and the answers `ai` picks. The layer's own
history keeps the call it is; the join reads that history without them.

* `Unlessoned ci ai Inv`: the layer below in a state `Inv` relates to some
  history whose lesson events taken out are `h`. With `ci` and `ai` picking
  nothing it is `Inv` itself (`unlessoned_none`).
* `Lawful.unlessoned`, `Answers.unlessoned`, `HeldOn.unlessoned`,
  `HandsOff.unlessoned`: what a join asks of the layer below holds of the
  unlessoned invariant. The layer below's own API is not called through a
  join, so its `call` clause is asked of no call (`Api.noCalls`).
* `told_recorded`: a told lesson that appends lesson events to the
  layer's history keeps the unlessoned invariant on the same history: the
  `Lessons.told` clause of `ChainIngress`.
* `chain_told_recorded`: a chain whose upper layer records told lessons
  records them in what crossed the chain too, and keeps `ChainInv`. -/

open Aeneas Aeneas.Std Result
open fictionet_core

namespace Machines
namespace Calls

variable {S Bl Ab Rq Rd Rf Ur Q A N K : Type}

/-- Whether an event is a lesson event: an API call `ci` picks, or an
answer `ai` picks. -/
def lessonEv (ci : Q → Bool) (ai : A → Bool) : Ev Bl Ab Rq Ur Rd Rf Q A N → Bool
  | .above (.call q) => ci q
  | .up (.answer x) => ai x
  | _ => false

/-- What crossed `h` with the lesson events taken out. -/
def unlesson (ci : Q → Bool) (ai : A → Bool) (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) :
    List (Ev Bl Ab Rq Ur Rd Rf Q A N) :=
  h.filter fun e => !lessonEv ci ai e

section Simp

variable {ci : Q → Bool} {ai : A → Bool}

@[simp] theorem unlesson_nil : unlesson ci ai ([] : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) = [] := rfl

@[simp] theorem unlesson_append (h h' : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) :
    unlesson ci ai (h ++ h') = unlesson ci ai h ++ unlesson ci ai h' := List.filter_append ..

@[simp] theorem unlesson_cons (e : Ev Bl Ab Rq Ur Rd Rf Q A N) (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) :
    unlesson ci ai (e :: h) = (if lessonEv ci ai e then [] else [e]) ++ unlesson ci ai h := by
  unfold unlesson
  cases hl : lessonEv ci ai e <;> simp [hl]

@[simp] theorem lessonEv_below (b : Bl) : lessonEv ci ai (.below b : Ev Bl Ab Rq Ur Rd Rf Q A N) = false := rfl
@[simp] theorem lessonEv_offered (b : Bl) :
    lessonEv ci ai (.offered b : Ev Bl Ab Rq Ur Rd Rf Q A N) = false := rfl
@[simp] theorem lessonEv_unsent (f : N) : lessonEv ci ai (.unsent f : Ev Bl Ab Rq Ur Rd Rf Q A N) = false := rfl
@[simp] theorem lessonEv_record (x : Ab) :
    lessonEv ci ai (.up (.record x) : Ev Bl Ab Rq Ur Rd Rf Q A N) = false := rfl
@[simp] theorem lessonEv_never (f : N) :
    lessonEv ci ai (.up (.never f) : Ev Bl Ab Rq Ur Rd Rf Q A N) = false := rfl
@[simp] theorem lessonEv_answer (x : A) :
    lessonEv ci ai (.up (.answer x) : Ev Bl Ab Rq Ur Rd Rf Q A N) = ai x := rfl
@[simp] theorem lessonEv_unit (rq : Rq) (o : List U8) :
    lessonEv ci ai (.above (.unit rq o) : Ev Bl Ab Rq Ur Rd Rf Q A N) = false := rfl
@[simp] theorem lessonEv_refusal (why : Ur) :
    lessonEv ci ai (.above (.refusal why) : Ev Bl Ab Rq Ur Rd Rf Q A N) = false := rfl
@[simp] theorem lessonEv_request (rq : Rq) :
    lessonEv ci ai (.above (.request rq) : Ev Bl Ab Rq Ur Rd Rf Q A N) = false := rfl
@[simp] theorem lessonEv_call (q : Q) :
    lessonEv ci ai (.above (.call q) : Ev Bl Ab Rq Ur Rd Rf Q A N) = ci q := rfl
@[simp] theorem lessonEv_down (d : Item Rd Rf) :
    lessonEv ci ai (.down d : Ev Bl Ab Rq Ur Rd Rf Q A N) = false := rfl
@[simp] theorem lessonEv_deferred (t : Nat) :
    lessonEv ci ai (.deferred t : Ev Bl Ab Rq Ur Rd Rf Q A N) = false := rfl
@[simp] theorem lessonEv_lost (t : Told Ab A N) :
    lessonEv ci ai (.lost t : Ev Bl Ab Rq Ur Rd Rf Q A N) = false := rfl
@[simp] theorem lessonEv_released :
    lessonEv ci ai (.released : Ev Bl Ab Rq Ur Rd Rf Q A N) = false := rfl

@[simp] theorem unlesson_lost (ls : List (Told Ab A N)) :
    unlesson ci ai (ls.map (Ev.lost (Bl := Bl) (Rq := Rq) (Ur := Ur) (Rd := Rd) (Rf := Rf) (Q := Q))) =
      ls.map Ev.lost := by
  induction ls <;> simp_all

@[simp] theorem unlesson_answer (a : layer.Arrival Ab Rf) :
    unlesson ci ai (answer a : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) = answer a := by
  cases a <;> simp [answer]

@[simp] theorem unlesson_pulled (p : layer.Pulled Ab) :
    unlesson ci ai (pulled p : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) = pulled p := by
  cases p <;> simp [pulled]

@[simp] theorem unlesson_replicate_deferred (k now : Nat) :
    unlesson ci ai (List.replicate k (Ev.deferred now : Ev Bl Ab Rq Ur Rd Rf Q A N)) =
      List.replicate k (.deferred now) := by
  induction k <;> simp_all [List.replicate_succ]

/-- With nothing picked, nothing is taken out. -/
@[simp] theorem unlesson_none (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) :
    unlesson (fun _ => false) (fun _ => false) h = h := by
  have hf : ∀ e : Ev Bl Ab Rq Ur Rd Rf Q A N,
      lessonEv (fun _ => false) (fun _ => false) e = false := by
    intro e; unfold lessonEv; split <;> rfl
  simp [unlesson, hf]

/-- A projection that reads nothing from lesson events reads the same of a
history with its lesson events taken out. -/
theorem filterMap_unlesson {β : Type} (g : Ev Bl Ab Rq Ur Rd Rf Q A N → Option β)
    (hg : ∀ e, lessonEv ci ai e = true → g e = none) (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) :
    (unlesson ci ai h).filterMap g = h.filterMap g := by
  induction h with
  | nil => rfl
  | cons e h ih =>
    by_cases he : lessonEv ci ai e = true
    · simp [unlesson, he, hg e he] at ih ⊢
      exact ih
    · have he' : lessonEv ci ai e = false := by simpa using he
      simp [unlesson, he'] at ih ⊢
      rw [List.filterMap_cons, List.filterMap_cons, ih]

/-- What came from below is what a history with its lesson events taken
out shows. -/
@[simp] theorem came_unlesson (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) :
    came (unlesson ci ai h) = came h :=
  filterMap_unlesson _ (by intro e he; cases e <;> first | rfl | simp [lessonEv] at he) h

/-- What was handed down is what a history with its lesson events taken
out shows. -/
@[simp] theorem downs_unlesson (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) :
    downs (unlesson ci ai h) = downs h :=
  filterMap_unlesson _ (by intro e he; cases e <;> first | rfl | simp [lessonEv] at he) h

/-- What a history with its lesson events taken out handed up: what it
handed up, the picked answers taken out. -/
def notLessonAnswer (ai : A → Bool) : Told Ab A N → Bool
  | .answer x => !ai x
  | _ => true

/-- What a history with its lesson events taken out took from above: what
it took, the picked calls taken out. -/
def notLessonCall (ci : Q → Bool) : Asked Rq Ur Q → Bool
  | .call q => !ci q
  | _ => true

/-- A projection that reads a lesson event as an item `p` drops reads a
history with its lesson events taken out as its reading of the history,
filtered by `p`. -/
theorem filterMap_unlesson_filter {β : Type} (g : Ev Bl Ab Rq Ur Rd Rf Q A N → Option β)
    (p : β → Bool)
    (hg : ∀ e, (g e).toList.filter p = if lessonEv ci ai e then [] else (g e).toList)
    (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) :
    (unlesson ci ai h).filterMap g = (h.filterMap g).filter p := by
  induction h with
  | nil => rfl
  | cons e h ih =>
    have he := hg e
    rw [List.filterMap_cons]
    by_cases hl : lessonEv ci ai e = true
    · simp only [hl, ite_true] at he
      cases hge : g e with
      | none => simp [unlesson, hl] at ih ⊢; exact ih
      | some b =>
        rw [hge] at he
        simp [unlesson, hl] at ih he ⊢
        simpa [List.filter_cons, he] using ih
    · have hl' : lessonEv ci ai e = false := by simpa using hl
      simp only [hl', Bool.false_eq_true, ite_false] at he
      cases hge : g e with
      | none => simp [unlesson, hl', hge] at ih ⊢; exact ih
      | some b =>
        rw [hge] at he
        simp [unlesson, hl', hge] at ih he ⊢
        simpa [List.filter_cons, he] using ih

@[simp] theorem ups_unlesson (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) :
    ups (unlesson ci ai h) = (ups h).filter (notLessonAnswer ai) := by
  refine filterMap_unlesson_filter _ _ (fun e => ?_) h
  cases e with
  | up t =>
    cases t with
    | answer x => cases hx : ai x <;> simp [Ev.asUp, notLessonAnswer, hx]
    | _ => simp [Ev.asUp, notLessonAnswer]
  | above w =>
    cases w with
    | call q => by_cases hc : ci q = true <;> simp [Ev.asUp, hc]
    | _ => simp [Ev.asUp]
  | _ => simp [Ev.asUp]

@[simp] theorem aboves_unlesson (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) :
    aboves (unlesson ci ai h) = (aboves h).filter (notLessonCall ci) := by
  refine filterMap_unlesson_filter _ _ (fun e => ?_) h
  cases e with
  | above w =>
    cases w with
    | call q => cases hq : ci q <;> simp [Ev.asAbove, notLessonCall, hq]
    | _ => simp [Ev.asAbove, notLessonCall]
  | up t =>
    cases t with
    | answer x => by_cases hc : ai x = true <;> simp [Ev.asAbove, hc]
    | _ => simp [Ev.asAbove]
  | _ => simp [Ev.asAbove]

@[simp] theorem losts_unlesson (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) :
    losts (unlesson ci ai h) = losts h :=
  filterMap_unlesson _ (by intro e he; cases e <;> first | rfl | simp [lessonEv] at he) h

end Simp

/-- The layer below as a join reads it: in a state `Inv` relates to some
history whose lesson events taken out are `h`. -/
def Unlessoned (ci : Q → Bool) (ai : A → Bool) (Inv : S → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop)
    (s : S) (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) : Prop :=
  ∃ h', Inv s h' ∧ unlesson ci ai h' = h

/-- With nothing picked, the unlessoned invariant is the invariant. -/
theorem unlessoned_none (Inv : S → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop) (s : S)
    (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) :
    Unlessoned (fun _ => false) (fun _ => false) Inv s h ↔ Inv s h :=
  ⟨fun ⟨h', i, e⟩ => by simpa [← e] using i, fun i => ⟨h, i, by simp⟩⟩

/-- An API whose calls are admitted nowhere: the layer below a join, whose
own API the join never calls. -/
def Api.noCalls (api : Api S Q A) : Api S Q A where
  call := api.call
  admits := fun _ _ => False

variable {ci : Q → Bool} {ai : A → Bool} {Inv : S → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
  {m : layer.Takes S Bl Ab Rf Ur Rq Rd N K} {backUp : Ur → Ab → Prop}

theorem HeldOn.unlessoned {s : S} {h' : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} {now : U64}
    (k : HeldOn m backUp Inv s h' now) :
    HeldOn m backUp (Unlessoned ci ai Inv) s (unlesson ci ai h') now where
  drop := by
    obtain ⟨s', e, i⟩ := k.drop
    exact ⟨s', e, _, i, by simp⟩
  held := by
    obtain ⟨o, e, ko⟩ := k.held
    refine ⟨o, e, fun x hx => ?_⟩
    obtain ⟨⟨s', e', i⟩, kr⟩ := ko x hx
    refine ⟨⟨s', e', _, i, by simp⟩, fun why hw => ?_⟩
    obtain ⟨k', ek, s'', er, i'⟩ := kr why hw
    exact ⟨k', ek, s'', er, _, i', by simp⟩

/-- A record the unlessoned history handed up the history handed up. -/
theorem HandsOff.unlessoned {ok : Ab → Prop} (hand : HandsOff Inv ok) :
    HandsOff (Unlessoned ci ai Inv) ok := by
  rintro s h x ⟨h', i, rfl⟩ mem
  exact hand s h' x i (List.mem_of_mem_filter mem)

theorem Answers.unlessoned {okT : U64 → Prop} {okL : Bl → Prop} (ha : Answers m backUp Inv okT okL) :
    Answers m backUp (Unlessoned ci ai Inv) okT okL where
  refused := by
    rintro s h s' now ht b x why okb ⟨h', i, rfl⟩ e hw
    obtain ⟨s'', er, i'⟩ := ha.refused now ht b x why okb i e hw
    exact ⟨s'', er, _, i', by simp⟩
  pulled := by
    rintro s h s' now ht x why ⟨h', i, rfl⟩ e hw
    obtain ⟨s'', er, i'⟩ := ha.pulled now ht x why i e hw
    exact ⟨s'', er, _, i', by simp⟩

theorem GrownOnly.unlessoned {P : Prop} {now : Nat} {h h' : List (Ev Bl Ab Rq Ur Rd Rf Q A N)}
    (g : GrownOnly P now h h') : GrownOnly P now (unlesson ci ai h) (unlesson ci ai h') := by
  obtain ⟨k, rfl, o⟩ := g
  exact ⟨k, by simp, o⟩

/-- **What a join asks of the layer below holds of its unlessoned
invariant.** Every call but the layer's own API (`Api.noCalls`, which a
join never calls) appends no lesson event. -/
theorem Lawful.unlessoned {api : Api S Q A} {bound : Nat} {back : Rf → Bl → Prop}
    {sized : Rq → Nat → Prop} {sizedDown : Rd → Nat → Prop} {okT : U64 → Prop}
    {inside : S → U64 → Prop} {okL : Bl → Prop} {headerEvidence : Option (S → Prop)}
    {fills : Option (Rq → Nat)} (hl : Lawful m api bound back backUp Inv sized sizedDown okT inside okL headerEvidence (fills := fills)) :
    Lawful m api.noCalls bound back backUp (Unlessoned ci ai Inv) sized sizedDown okT inside okL headerEvidence fills where
  arrive := by
    rintro s h now ht b okb ⟨h', i, rfl⟩
    obtain ⟨a, s', e, hb, k⟩ := hl.arrive now ht b okb i
    refine ⟨a, s', e, hb, ?_⟩
    rcases k with ⟨ls, j, hk⟩ | ⟨rfl, j⟩
    · refine Or.inl ⟨ls, fun hne => ⟨_, j hne, by simp⟩, fun ha => ?_⟩
      simpa using (hk ha).unlessoned (ci := ci) (ai := ai)
    · exact Or.inr ⟨rfl, _, j, by simp⟩
  pull := by
    rintro s h now ht ⟨h', i, rfl⟩
    obtain ⟨p, s', e, i'⟩ := hl.pull now ht i
    exact ⟨p, s', e, _, i', by simp⟩
  call := by
    rintro s h now ht q ha
    exact ha.elim
  header := by
    rintro s h rq ⟨h', i, rfl⟩
    have decision := hl.header rq i
    apply withArrivalEvidence_map _ decision
    rintro ⟨o, prepared, e, i', e', k, kn⟩
    refine ⟨o, prepared, e, ⟨_, i', rfl⟩, e', fun hd ho => ?_,
      fun f hf now ht => ⟨_, kn f hf now ht, by simp⟩⟩
    obtain ⟨b1, b2, wrap, refusal⟩ := k hd ho
    refine ⟨b1, b2, fun now ht out hlen hsz => ?_, fun f sel => ?_⟩
    · obtain ⟨s', out', ew, l1, l2, sz, i''⟩ := wrap now ht out hlen hsz
      exact ⟨s', out', ew, l1, l2, sz, _, i'', by simp⟩
    · obtain ⟨g, eg, kg⟩ := refusal f sel
      exact ⟨g, eg, fun now ht => ⟨_, kg now ht, by simp⟩⟩
  want := by
    rintro s h now ht rq ⟨h', i, rfl⟩
    obtain ⟨s', e, i'⟩ := hl.want now ht rq i
    exact ⟨s', e, _, i', rfl⟩
  prepare := by
    rintro s h now ht ⟨h', i, rfl⟩
    obtain ⟨o, s', h'', e, g, i', k⟩ := hl.prepare now ht i
    refine ⟨o, s', unlesson ci ai h'', e, g.unlessoned, ⟨_, i', rfl⟩, fun hd ho => ?_⟩
    obtain ⟨b1, b2, emit, unsent, deferred⟩ := k hd ho
    refine ⟨b1, b2, fun out hout => ?_, fun f => ?_, ?_⟩
    · obtain ⟨s'', out', e', len, i''⟩ := emit out hout
      exact ⟨s'', out', e', len, _, i'', by simp⟩
    · obtain ⟨s'', e', i''⟩ := unsent f
      exact ⟨s'', e', _, i'', by simp⟩
    · obtain ⟨s'', e', i''⟩ := deferred
      exact ⟨s'', e', _, i'', by simp⟩
  unblocked := by
    rintro s h ⟨h', i, rfl⟩
    obtain ⟨s', e, i'⟩ := hl.unblocked i
    exact ⟨s', e, _, i', rfl⟩
  wake := by
    rintro s h ⟨h', i, rfl⟩
    exact hl.wake i

/-- **A told lesson recorded as the call it is keeps the unlessoned
invariant on the same history**: the `Lessons.told` clause, for a layer
whose `told` is its API call `q` with answer `a`, both picked. -/
theorem told_recorded {L Lesson : Type} {tells : layer.Told L Lesson}
    {I : L → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop} {okT : U64 → Prop} {valid : Lesson → Prop}
    (rec : ∀ {l h now x}, okT now → I l h → valid x → ∃ l' q a, tells.told l now x = ok l' ∧
      I l' (h ++ [.above (.call q), .up (.answer a)]) ∧ ci q = true ∧ ai a = true) :
    ∀ {l h now x}, okT now → Unlessoned ci ai I l h → valid x →
      ∃ l', tells.told l now x = ok l' ∧ Unlessoned ci ai I l' h := by
  rintro l h now x ht ⟨h', i, rfl⟩ hv
  obtain ⟨l', q, a, e, i', hq, ha⟩ := rec ht i hv
  exact ⟨l', e, _, i', by simp [hq, ha]⟩

section Chain

variable {L U Bl Ab Ab' Rq Rq' Rd Rf Ur Ur' Q A Q' A' N KL KU Lesson T : Type}
  {lo : layer.Takes L Bl Ab Rf Ur Rq Rd N KL} {up : layer.Takes U Ab Ab' Ur Ur' Rq' Rq N KU}
  {tells : layer.Told L Lesson} {learns : layer.Learns U Lesson} {tellsU : layer.Told U T}
  {I₁ : L → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
  {I₂ : U → List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N) → Prop}
  {okT : U64 → Prop} {valid : T → Prop} {ci : Q' → Bool} {ai : A' → Bool}

/-- **A chain told what its upper layer is told records the same call.**
Telling a chain tells its upper layer (`Chain::told`); when that is the
upper layer's API call `q` answered `a`, recorded in what crossed it, the
chain records the same call and answer in what crossed the chain (the
chain's API is its upper layer's), and `ChainInv` holds after it. -/
theorem chain_told_recorded
    (rec : ∀ {u h now x}, okT now → I₂ u h → valid x → ∃ u' q a, tellsU.told u now x = ok u' ∧
      I₂ u' (h ++ [.above (.call q), .up (.answer a)]) ∧ ci q = true ∧ ai a = true) :
    ∀ {s H now x}, okT now → ChainInv lo up I₁ I₂ s H → valid x →
      ∃ s' q a, (layer.Chain.Insts.Fictionet_coreLayerTold tells up up.LayerInst lo learns tellsU).told
          s now x = ok s' ∧
        ChainInv lo up I₁ I₂ s' (H ++ [.above (.call q), .up (.answer a)]) ∧ ci q = true ∧ ai a = true := by
  rintro s H now x ht ⟨h₁, h₂, i₁, i₂, lk, eb, ev, ed, eu, ea, eh, dk⟩ hv
  obtain ⟨u', q, a, e, i₂', hq, ha⟩ := rec ht i₂ hv
  refine ⟨{ s with upper := u' }, q, a, ?_, ⟨h₁, _, i₁, i₂', ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩⟩, hq, ha⟩
  · simp [layer.Chain.Insts.Fictionet_coreLayerTold.told, e]
  all_goals simp [lk.up, lk.down, lk.failed, lk.waiting, eb, ev, ed, eu, ea, eh, dk.lower, dk.upper, dk.resolving, dk.failed]

end Chain

end Calls
end Machines

#print axioms Machines.Calls.told_recorded
#print axioms Machines.Calls.chain_told_recorded
#print axioms Machines.Calls.Lawful.unlessoned
#print axioms Machines.Calls.Answers.unlessoned
