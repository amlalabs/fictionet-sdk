import LayerOnTime

/-! # A layer from the state where a native step began, with its events on the clock

`LayerTimed` keeps the log and the history a layer had when a step began in front, and says that the
log went on from there on the clock of the calls at `T` (`Stamped`, of core): each event is at that
clock, and no deadline that could still be met was missed. A layer that meets its RFC keeps it in every
call at `T`. -/

open Aeneas Aeneas.Std Result fictionet_core
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

variable {S Bl Ab Rq Rd Rf Ur Q A N K E B U W D : Type}

/-- Calls at `T`, and then more of them. -/
theorem _root_.Machines.Calls.Stamped.trans {r : Rfc E B U W D} {T : U64} {g l l' : List E}
    (first : Stamped r g T l) (next : Stamped r l T l') : Stamped r g T l' := by
  obtain ⟨es, rfl, at_, on⟩ := next
  exact first.grow at_ on

/-- What a preparation logged. Where it offered nothing, no deadline of the next millisecond is missed either. -/
theorem _root_.Machines.Calls.Stamped.prepared {r : Rfc E B U W D} {T : U64} {g l es : List E} {O : Type} {offer : Option O}
    (stamped : Stamped r g T l) (at_ : r.At (r.clock l T) es)
    (offered : ∀ header, offer = some header → OnTime r l es (r.clock l T) (r.clock l T))
    (idle : offer = none → OnTime r l es (r.clock l T + 1) (r.clock l T)) : Stamped r g T (l ++ es) := by
  cases offer with
  | none => exact stamped.grow_quiet at_ (idle rfl)
  | some header => exact stamped.grow at_ (offered header rfl)

/-- The layer went on from the log `l₀` and the history `h₀` by calls at `T`: `h` passed since, and
the log grew on the clock. -/
def LayerTimed (Rel : S → List E → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop) (r : Rfc E B U W D) (T : U64)
    (l₀ : List E) (h₀ : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) (s : S) (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) : Prop :=
  ∃ es, Rel s (l₀ ++ es) (h₀ ++ h) ∧ Stamped r l₀ T (l₀ ++ es)

variable {m : layer.Takes S Bl Ab Rf Ur Rq Rd N K} {api : Api S Q A}
  {r : Rfc E B U W D} {rd : Reading B U W D (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)}
  {bound : Nat} {back : Rf → Bl → Prop} {backUp : Ur → Ab → Prop}
  {Rel : S → List E → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
  {sized : Rq → Nat → Prop} {sizedDown : Rd → Nat → Prop} {T : U64}

/-- Nothing has passed yet. -/
theorem LayerTimed.start {s : S} {l₀ : List E} {h₀ : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} (rel : Rel s l₀ h₀) :
    LayerTimed Rel r T l₀ h₀ s [] :=
  ⟨[], by simpa using rel, by simpa using Stamped.refl (r := r) l₀ T⟩

/-- A call at `T` whose events are at its clock and keep the deadlines. -/
theorem LayerTimed.grow {s : S} {l₀ l es : List E} {h₀ h xs : List (Ev Bl Ab Rq Ur Rd Rf Q A N)}
    (stamped : Stamped r l₀ T (l₀ ++ l)) (rel : Rel s (l₀ ++ l ++ es) (h₀ ++ h ++ xs))
    (timed : r.At (r.clock (l₀ ++ l) T) es)
    (kept : OnTime r (l₀ ++ l) es (r.clock (l₀ ++ l) T) (r.clock (l₀ ++ l) T)) :
    LayerTimed Rel r T l₀ h₀ s (h ++ xs) :=
  ⟨l ++ es, by simpa only [List.append_assoc] using rel,
    by simpa only [List.append_assoc] using stamped.grow timed kept⟩

/-- The same, where nothing passed. -/
theorem LayerTimed.silent {s : S} {l₀ l es : List E} {h₀ h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)}
    (stamped : Stamped r l₀ T (l₀ ++ l)) (rel : Rel s (l₀ ++ l ++ es) (h₀ ++ h))
    (timed : r.At (r.clock (l₀ ++ l) T) es)
    (onTime : OnTime r (l₀ ++ l) es (r.clock (l₀ ++ l) T) (r.clock (l₀ ++ l) T)) :
    LayerTimed Rel r T l₀ h₀ s h :=
  ⟨l ++ es, by simpa only [List.append_assoc] using rel, by
    simpa only [List.append_assoc] using stamped.grow timed onTime⟩

/-- A call that left the log as it was. -/
theorem LayerTimed.quiet {s : S} {l₀ l : List E} {h₀ h xs : List (Ev Bl Ab Rq Ur Rd Rf Q A N)}
    (stamped : Stamped r l₀ T (l₀ ++ l)) (rel : Rel s (l₀ ++ l) (h₀ ++ h ++ xs)) :
    LayerTimed Rel r T l₀ h₀ s (h ++ xs) :=
  ⟨l, by simpa only [List.append_assoc] using rel, stamped⟩

private theorem heldThen_timed {s : S} {l₀ l : List E} {h₀ h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)}
    (stamped : Stamped r l₀ T (l₀ ++ l)) (held : HeldThen m r backUp Rel s (l₀ ++ l) (h₀ ++ h) T) :
    HeldOn m backUp (LayerTimed Rel r T l₀ h₀) s h T where
  drop := by
    obtain ⟨s', es, e, r', at', on⟩ := held.drop
    exact ⟨s', e, .grow stamped r' at' on⟩
  held := by
    obtain ⟨o, e, ko⟩ := held.held
    refine ⟨o, e, fun x hx => ?_⟩
    obtain ⟨⟨s', es, e', r', at', on⟩, kr⟩ := ko x hx
    refine ⟨⟨s', e', .grow stamped r' at' on⟩, fun why hw => ?_⟩
    obtain ⟨k', ek, s'', es', er, r'', at'', on'⟩ := kr why hw
    exact ⟨k', ek, s'', er, .grow stamped r'' at'' on'⟩

/-- A layer that meets its RFC stays lawful in the calls at `T`, with the history before kept in front and
its events on the clock. -/
theorem MeetsRfc.lawful_timed {al : Bool} {ev : Option (Bl → Prop)} {fills : Option (Rq → Nat)}
    (meets : MeetsRfc m api r rd bound back backUp Rel sized sizedDown al ev fills) (T : U64) (l₀ : List E)
    (h₀ : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) :
    Lawful m api bound back backUp (LayerTimed Rel r T l₀ h₀) sized sizedDown (fun now => now = T)
      (fun _ _ => False) (evidenceOk ev) (fills := fills) where
  arrive := by
    rintro s h now rfl b okb ⟨l, rel, st⟩
    obtain ⟨a, s', e, hb, k⟩ := withArrivalEvidence_apply okb (meets.arrive now b rel)
    refine ⟨a, s', e, hb, ?_⟩
    rcases k with ⟨es, r', at', on, hk, -⟩ | ⟨da, -, -, es, r', at', on⟩
    · refine .inl ⟨[], fun hne => ?_, fun ha => ?_⟩
      · rw [List.map_nil, List.append_nil]; exact .grow st (r' hne) at' on
      · have st' : Stamped r l₀ now (l₀ ++ (l ++ es)) := by
          simpa only [List.append_assoc] using st.grow at' on
        have held := heldThen_timed (h := h ++ [.below b]) st'
          (by simpa only [List.append_assoc] using hk ha)
        subst ha
        simpa [answer] using held
    · exact .inr ⟨da, .grow st r' at' on⟩
  pull := by
    rintro s h now rfl ⟨l, rel, st⟩
    obtain ⟨p, s', es, e, r', at', on, -⟩ := meets.pull now rel
    exact ⟨p, s', e, .grow st r' at' on⟩
  call := by
    rintro s h now rfl q ha ⟨l, rel, st⟩
    obtain ⟨x, s', es, e, r', at', on⟩ := meets.call now q ha rel
    exact ⟨x, s', e, .grow st r' at' on⟩
  header := by
    rintro s h rq ⟨l, rel, st⟩
    obtain ⟨o, prepared, e, relPrepared, stable, k, -, kn⟩ := meets.header rq rel
    refine ⟨o, prepared, e, ⟨l, relPrepared, st⟩, stable, fun hd ho => ?_, fun f ho now hn => ?_⟩
    · obtain ⟨bd, bl, k, ku⟩ := k hd ho
      refine ⟨bd, bl, fun now hn out hl hsz => ?_, fun f selected => ?_⟩
      · subst hn
        obtain ⟨s', out', es, ew, l', d', sd', r', at', on⟩ := k now out hl hsz
        exact ⟨s', out', ew, l', d', sd', .grow st r' at' on⟩
      · obtain ⟨g, eg, kg⟩ := ku f selected
        refine ⟨g, eg, fun now hn => ?_⟩
        subst hn
        obtain ⟨es, r', at', on⟩ := kg now
        exact .grow st r' at' on
    · subst hn
      obtain ⟨es, r', at', on⟩ := kn f ho now
      exact .grow st r' at' on
  want := by
    rintro s h now rfl rq ⟨l, rel, st⟩
    obtain ⟨s', es, e, r', at', on⟩ := meets.want now rq rel
    exact ⟨s', e, l ++ es, by simpa only [List.append_assoc] using r',
      by simpa only [List.append_assoc] using st.grow at' on⟩
  prepare := by
    rintro s h now rfl ⟨l, rel, st⟩
    obtain ⟨o, s', es, e, r', at', ks, kn⟩ := meets.prepare now rel
    cases o with
    | none =>
      obtain ⟨on, -⟩ := kn rfl
      exact ⟨none, s', h, e, .refl h, ⟨l ++ es, by simpa only [List.append_assoc] using r',
        by simpa only [List.append_assoc] using st.grow_quiet at' on⟩, fun hd ho => by cases ho⟩
    | some hd₀ =>
      obtain ⟨bd, sd, on, ke, ku, kd⟩ := ks hd₀ rfl
      have st' : Stamped r l₀ now (l₀ ++ (l ++ es)) := by
        simpa only [List.append_assoc] using st.grow at' on
      refine ⟨some hd₀, s', h, e, .refl h, ⟨l ++ es, by simpa only [List.append_assoc] using r', st'⟩,
        fun hd ho => ?_⟩
      obtain rfl := Option.some.inj ho
      refine ⟨bd, sd, fun out hlen => ?_, fun f => ?_, ?_⟩
      · obtain ⟨s'', out', es', ee, l', r'', at'', on'⟩ := ke out hlen
        exact ⟨s'', out', ee, l', .grow st' (by simpa only [List.append_assoc] using r'')
          (by simpa only [List.append_assoc] using at'') (by simpa only [List.append_assoc] using on')⟩
      · obtain ⟨s'', es', eu, r'', at'', on'⟩ := ku f
        exact ⟨s'', eu, .grow st' (by simpa only [List.append_assoc] using r'')
          (by simpa only [List.append_assoc] using at'') (by simpa only [List.append_assoc] using on')⟩
      · obtain ⟨s'', es', ed, ⟨r'', -⟩, at'', on'⟩ := kd
        exact ⟨s'', ed, .grow st' (by simpa only [List.append_assoc] using r'')
          (by simpa only [List.append_assoc] using at'') (by simpa only [List.append_assoc] using on')⟩
  unblocked := by
    rintro s h ⟨l, rel, st⟩
    obtain ⟨s', e, r'⟩ := meets.unblocked rel
    exact ⟨s', e, l, r', st⟩
  wake := by
    rintro s h ⟨l, rel, -⟩
    obtain ⟨w, e, -⟩ := meets.wake rel
    exact ⟨w, e⟩

theorem MeetsRfc.answers_timed {al : Bool} {ev : Option (Bl → Prop)} {fills : Option (Rq → Nat)}
    (meets : MeetsRfc m api r rd bound back backUp Rel sized sizedDown al ev fills) (T : U64) (l₀ : List E)
    (h₀ : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) :
    Answers m backUp (LayerTimed Rel r T l₀ h₀) (fun now => now = T) (evidenceOk ev) where
  refused := by
    rintro s h s' now rfl b x why okb ⟨l, rel, st⟩ ea hb
    obtain ⟨a, s₁, e, -, k⟩ := withArrivalEvidence_apply okb (meets.arrive now b rel)
    rw [ea] at e
    simp only [ok.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    rcases k with ⟨es, -, at', on, -, k⟩ | ⟨c, -⟩
    · obtain ⟨s'', es', er, r'', at'', on'⟩ := k x rfl why hb
      have st' : Stamped r l₀ now (l₀ ++ (l ++ es)) := by
        simpa only [List.append_assoc] using st.grow at' on
      exact ⟨s'', er, .grow st' (by simpa [answer, List.append_assoc] using r'')
        (by simpa only [List.append_assoc] using at'') (by simpa only [List.append_assoc] using on')⟩
    · cases c
  pulled := by
    rintro s h s' now rfl x why ⟨l, rel, st⟩ ep hb
    obtain ⟨p, s₁, es, e, -, at', on, k⟩ := meets.pull now rel
    rw [ep] at e
    simp only [ok.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    obtain ⟨s'', es', er, r'', at'', on'⟩ := k x rfl why hb
    have st' : Stamped r l₀ now (l₀ ++ (l ++ es)) := by
      simpa only [List.append_assoc] using st.grow at' on
    exact ⟨s'', er, .grow st' (by simpa only [List.append_assoc] using r'')
      (by simpa only [List.append_assoc] using at'') (by simpa only [List.append_assoc] using on')⟩

#print axioms MeetsRfc.lawful_timed
#print axioms MeetsRfc.answers_timed

end StackGlue.Poll
