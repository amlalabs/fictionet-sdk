module
public import LayerRfc.Calls

/-! # `MeetsRfc` of a spec with the same events and other runs

A layer that meets the spec `r` meets a spec with the same inputs, outputs and
times whose `Allowed`, `Finished` and `controlOnly` are others (`withRuns`),
when at every related state the other spec allows the log and it can be
finished there whenever `r`'s can. -/

public section

open Aeneas Aeneas.Std Result
open fictionet_core

namespace Machines
namespace Calls

variable {S E B U W D Bl Ab Rq Rd Rf Ur Q A N K : Type}

/-- The spec `r` with other runs: which logs it allows, which are finished, and
after which an arrival may be left untaken. -/
@[expose] def withRuns (r : Rfc E B U W D) (allowed finished : List E → Prop) (control : List E → B → Prop) :
    Rfc E B U W D :=
  { r with Allowed := allowed, Finished := finished, controlOnly := control }

section Same

variable {r : Rfc E B U W D} {allowed finished : List E → Prop} {control : List E → B → Prop}

theorem withRuns_latest (l : List E) : (withRuns r allowed finished control).latest l = r.latest l := by
  induction l with
  | nil => rfl
  | cons e l ih => simp only [Rfc.latest, ih]; rfl

theorem withRuns_clock (l : List E) (now : U64) :
    (withRuns r allowed finished control).clock l now = r.clock l now := by
  simp only [Rfc.clock, withRuns_latest]

theorem recoverable_of_withRuns (fewer : ∀ l, finished l → r.Finished l) {l : List E} {t : Nat}
    (h : (withRuns r allowed finished control).Recoverable l t) : r.Recoverable l t := by
  obtain ⟨ext, own, from', fin⟩ := h
  exact ⟨ext, own, from', fewer _ fin⟩

end Same

/-- The deadline clause of the spec with other runs, from `r`'s, when the log
after the events can be finished by the other spec whenever by `r`. -/
theorem OnTime.withRuns {r : Rfc E B U W D} {allowed finished : List E → Prop}
    {control : List E → B → Prop} (fewer : ∀ l, finished l → r.Finished l) {l es : List E} {t t' : Nat}
    (finish : r.Recoverable (l ++ es) t → (withRuns r allowed finished control).Recoverable (l ++ es) t)
    (h : OnTime r l es t t') : OnTime (Calls.withRuns r allowed finished control) l es t t' :=
  fun rec => finish (h (recoverable_of_withRuns fewer rec))

theorem withArrivalEvidence_imp {check : Option (Bl → Prop)} {b : Bl} {P P' : Prop} (imp : P → P')
    (h : withArrivalEvidence check b P) : withArrivalEvidence check b P' := by
  cases check with
  | none => exact imp h
  | some _ => exact fun e => imp (h e)

/-- `MeetsRfc` of a spec with the same events and other runs. `finish`: at a
related state the other spec can finish the log whenever `r` can. `quiets`: what a
quiet layer with no wake leaves is as `r` says. An arrival
that answers `Held` leaves no related state, so its deadline clause is asked
for (`held`), with `r`'s `HeldThen` for the same events. -/
theorem MeetsRfc.withRuns {m : layer.Takes S Bl Ab Rf Ur Rq Rd N K} {api : Api S Q A} {r : Rfc E B U W D}
    {rd : Reading B U W D (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)}
    {bound : Nat} {back : Rf → Bl → Prop} {backUp : Ur → Ab → Prop}
    {Rel : S → List E → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
    {sized : Rq → Nat → Prop} {sizedDown : Rd → Nat → Prop} {fills : Option (Rq → Nat)} {allowLowerWait : Bool}
    {arrivalEvidence : Option (Bl → Prop)}
    (M : MeetsRfc m api r rd bound back backUp Rel sized sizedDown allowLowerWait arrivalEvidence fills)
    {allowed finished : List E → Prop} {control : List E → B → Prop}
    (allows : ∀ {s l h}, Rel s l h → allowed l)
    (fewer : ∀ l, finished l → r.Finished l)
    (quiets : ∀ {s l h w}, Rel s l h → m.LayerInst.wake s = ok w → w.val = U64.max →
      r.Recoverable l (r.latest l) → QuietEnd allowLowerWait m s (r.Finished l) →
        QuietEnd allowLowerWait m s (finished l))
    (controls : ∀ l b, r.controlOnly l b → control l b)
    (finish : ∀ {s l h t}, Rel s l h → r.Recoverable l t →
      (withRuns r allowed finished control).Recoverable l t)
    (held : ∀ {s l h s'} (now : U64) (b : Bl), Rel s l h → m.arrive s now b = ok (.Held, s') →
      ∃ es, r.At (r.clock l now) es ∧
        OnTime (Calls.withRuns r allowed finished control) l es (r.clock l now) (r.clock l now) ∧
        HeldThen m r backUp Rel s' (l ++ es) (h ++ [.below b]) now) :
    MeetsRfc m api (Calls.withRuns r allowed finished control) rd bound back backUp Rel sized sizedDown
      allowLowerWait arrivalEvidence fills := by
  have onTime : ∀ {s l h es t t'}, Rel s (l ++ es) h → OnTime r l es t t' →
      OnTime (Calls.withRuns r allowed finished control) l es t t' :=
    fun rel h => h.withRuns fewer (finish rel)
  have heldThen : ∀ {s l h now}, HeldThen m r backUp Rel s l h now →
      HeldThen m (Calls.withRuns r allowed finished control) backUp Rel s l h now := by
    intro s l h now H
    refine ⟨?_, ?_⟩
    · obtain ⟨s', es, ran, rel, at', time⟩ := H.drop
      exact ⟨s', es, ran, rel, by rw [withRuns_clock]; exact at', by rw [withRuns_clock]; exact onTime rel time⟩
    · obtain ⟨o, ran, each⟩ := H.held
      refine ⟨o, ran, fun x hx => ?_⟩
      obtain ⟨⟨s', es, ran', rel, at', time⟩, refuse⟩ := each x hx
      refine ⟨⟨s', es, ran', rel, by rw [withRuns_clock]; exact at',
        by rw [withRuns_clock]; exact onTime rel time⟩, fun why hb => ?_⟩
      obtain ⟨k, hk, s'', es'', ran'', rel'', at'', time''⟩ := refuse why hb
      exact ⟨k, hk, s'', es'', ran'', rel'', by rw [withRuns_clock]; exact at'',
        by rw [withRuns_clock]; exact onTime rel'' time''⟩
  refine
    { kept := ?_, arrive := ?_, call := ?_, pull := ?_, header := ?_, want := ?_, prepare := ?_
      unblocked := M.unblocked, wake := ?_, progress := ?_ }
  · intro s l h rel
    have k := M.kept rel
    exact ⟨allows rel, k.below, k.above, k.up, k.down⟩
  · intro s l h now b rel
    refine withArrivalEvidence_imp (fun arrived => ?_) (M.arrive now b rel)
    simp only [withRuns_clock]
    obtain ⟨a, s', ran, hands, taken | ⟨done, owes, ctl, es, rel', at', time⟩⟩ := arrived
    · refine ⟨a, s', ran, hands, .inl ?_⟩
      by_cases isHeld : a = .Held
      · subst isHeld
        obtain ⟨es, at', time, H⟩ := held now b rel ran
        exact ⟨es, fun ne => absurd rfl ne, at', time, fun _ => heldThen H, fun _ up => by cases up⟩
      · obtain ⟨es, rel', at', time, -, refuse⟩ := taken
        refine ⟨es, rel', at', onTime (rel' isHeld) time, fun h => absurd h isHeld, fun x up why hb => ?_⟩
        obtain ⟨s'', es', ran', rel'', at'', time'⟩ := refuse x up why hb
        exact ⟨s'', es', ran', rel'', at'', onTime rel'' time'⟩
    · exact ⟨a, s', ran, hands, .inr ⟨done, owes, controls _ _ ctl, es, rel', at', onTime rel' time⟩⟩
  · intro s l h now q adm rel
    simp only [withRuns_clock]
    obtain ⟨x, s', es, ran, rel', at', time⟩ := M.call now q adm rel
    exact ⟨x, s', es, ran, rel', at', onTime rel' time⟩
  · intro s l h now rel
    simp only [withRuns_clock]
    obtain ⟨p, s', es, ran, rel', at', time, refuse⟩ := M.pull now rel
    refine ⟨p, s', es, ran, rel', at', onTime rel' time, fun x up why hb => ?_⟩
    obtain ⟨s'', es', ran', rel'', at'', time'⟩ := refuse x up why hb
    exact ⟨s'', es', ran', rel'', at'', onTime rel'' time'⟩
  · intro s l h rq rel
    simp only [withRuns_clock]
    obtain ⟨o, prepared, ran, rel', again, now', later, never⟩ := M.header rq rel
    refine ⟨o, prepared, ran, rel', again, fun hd eq => ?_, later, fun f eq now => ?_⟩
    · obtain ⟨len, least, wrap, refusal⟩ := now' hd eq
      refine ⟨len, least, fun now out fits sz => ?_, fun f selected => ?_⟩
      · obtain ⟨s', out', es, ran', same, tail, szd, rel'', at', time⟩ := wrap now out fits sz
        exact ⟨s', out', es, ran', same, tail, szd, rel'', at', onTime rel'' time⟩
      · obtain ⟨g, ran', each⟩ := refusal f selected
        refine ⟨g, ran', fun now => ?_⟩
        obtain ⟨es, rel'', at', time⟩ := each now
        exact ⟨es, rel'', at', onTime rel'' time⟩
    · obtain ⟨es, rel'', at', time⟩ := never f eq now
      exact ⟨es, rel'', at', onTime rel'' time⟩
  · intro s l h now rq rel
    simp only [withRuns_clock]
    obtain ⟨s', es, ran, rel', at', time⟩ := M.want now rq rel
    exact ⟨s', es, ran, rel', at', onTime rel' time⟩
  · intro s l h now rel
    simp only [withRuns_clock, withRuns_latest]
    obtain ⟨o, s', es, ran, rel', at', some', none'⟩ := M.prepare now rel
    refine ⟨o, s', es, ran, rel', at', fun hd eq => ?_, fun eq => ?_⟩
    · obtain ⟨len, szd, time, emit, unsent, s'', es', ran', ⟨rel'', defers⟩, at'', time'⟩ := some' hd eq
      refine ⟨len, szd, onTime rel' time, fun out fits => ?_, fun f => ?_,
        s'', es', ran', ⟨rel'', ?_⟩, at'', onTime rel'' time'⟩
      · obtain ⟨s'', out', es', ran', same, rel'', at'', time'⟩ := emit out fits
        exact ⟨s'', out', es', ran', same, rel'', at'', onTime rel'' time'⟩
      · obtain ⟨s'', es', ran', rel'', at'', time'⟩ := unsent f
        exact ⟨s'', es', ran', rel'', at'', onTime rel'' time'⟩
      · simp only [withRuns_clock]
        exact defers
    · obtain ⟨time, quiet⟩ := none' eq
      refine ⟨onTime rel' time, fun nothing => ?_⟩
      obtain ⟨due, still⟩ := quiet nothing
      refine ⟨due, fun w wk never rec => ?_⟩
      have rec' := recoverable_of_withRuns fewer rec
      exact quiets rel' wk never rec' (still w wk never rec')
  · intro s l h rel
    simp only [withRuns_latest]
    obtain ⟨w, ran, before⟩ := M.wake rel
    exact ⟨w, ran, fun rec t no => before (recoverable_of_withRuns fewer rec) t fun yes => no (finish rel yes)⟩
  · simp only [withRuns_clock]
    exact M.progress

end Calls
end Machines
