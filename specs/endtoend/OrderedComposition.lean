import Stack

namespace EndToEnd.Composition
open Aeneas Aeneas.Std Result fictionet_core Machines

/-- The finite source supplied by the driver. Its returned suffix identifies
the consumed prefix even when the offered items have equal values. -/
def source (T : Type) : Source (List T) T where
  next xs := match xs with
    | [] => ok (none, [])
    | x :: rest => ok (some x, rest)
  ready := Source.ready.default T
  skip := Source.skip.default T
  front xs := ok xs.head?
  discard xs := ok xs.tail
  octets := Source.octets.default T

def fifo (T : Type) : Outlet (List T) T where
  K := Nat
  rank := ⟨(· < ·), Nat.lt_wfRel.wf, Nat.lt_trans⟩
  measure := List.length
  holds xs := xs ≠ []
  give xs o ys := match o with
    | some x => xs = x :: ys
    | none => xs = [] ∧ ys = []
  some_lt := by rintro _ _ _ rfl; simp
  some_holds := by rintro _ _ _ rfl; simp
  none_same := by rintro _ _ ⟨rfl, rfl⟩; simp

theorem source_fifo (T : Type) : SourceRefines (source T) (fifo T) Eq := by
  refine ⟨?_, ready_default rfl rfl, ?_⟩
  · rintro xs _ rfl
    cases xs with
    | nil => exact ⟨none, [], [], rfl, ⟨rfl, rfl⟩, rfl⟩
    | cons x xs => exact ⟨some x, xs, xs, rfl, rfl, rfl⟩
  · rintro xs _ rfl
    cases xs with
    | nil => exact ⟨none, [], rfl, rfl, rfl⟩
    | cons x xs => exact ⟨some x, xs, rfl, rfl, rfl⟩

theorem fifo_suffix {start xs rest : List T} (h : Gives (fifo T).give start xs rest) :
    start = xs ++ rest := by
  induction h with
  | nil => rfl
  | some g _ ih => exact g.trans (congrArg (List.cons _) ih)
  | none g _ ih => exact (g.1.trans g.2.symm).trans ih

private theorem remaining {src : Source S T} (pre : Pulls src s xs m)
    (full : Pulls src s (xs ++ ys) t) : Pulls src m ys t := by
  induction pre with
  | nil => exact full
  | cons e _ ih =>
    cases full with
    | cons first rest =>
      rw [e] at first
      simp only [ok.injEq, Prod.mk.injEq, true_and] at first
      subst first
      exact ih rest

/-- The previewed suffix can still be pulled from the *actual* post-skip
state. Both witnesses follow the translated next calls from the full preview. -/
private theorem batch {src : Source S T} {out : Outlet A T}
    (h : SourceRefines src out R) (rel : R s a) (shown : src.ready s = ok sl)
    {n : Usize} (fits : n.val ≤ sl.val.length) (skipped : src.skip s n = ok s') :
    ∃ a', Gives out.give a (sl.val.take n.val) a' ∧ R s' a' ∧
      ∃ b, Gives out.give a' (sl.val.drop n.val) b := by
  obtain ⟨preview, e, law⟩ := h.ready s a rel
  rw [shown] at e
  simp only [ok.injEq] at e
  subst e
  obtain ⟨m, e, pre⟩ := law n fits
  rw [skipped] at e
  simp only [ok.injEq] at e
  subst e
  obtain ⟨last, _, full⟩ := law sl.len (by simp)
  have all : Pulls src s (sl.val.take n.val ++ sl.val.drop n.val) last := by
    simpa only [List.take_append_drop, Slice.len_val, Slice.length, List.take_length] using full
  obtain ⟨a', taken, r'⟩ := h.pulls pre rel
  obtain ⟨b, tail, _⟩ := h.pulls (remaining pre all) r'
  exact ⟨a', taken, r', b, tail⟩

inductive Event (B U W D : Type) where
  | below (now : Time) (offer rest : List B) (wake : Option Time)
  | above (now : Time) (offer rest : List W) (wake : Option Time)
  | nextUp (item : Option U)
  | nextDown (item : Option D)
  | skipUp (preview : List U) (count : Usize)
  | skipDown (preview : List D) (count : Usize)

variable {S A B U W D : Type}

/-- Paired preview/skip is atomic at the trusted dispatcher. Out-of-range
skips are outside its API. The event includes the whole observed preview. -/
def Called (m : Layer S B U W D) (s : S) : Event B U W D → S → Prop
  | .below t xs rest wake, s' => m.below.step (source _) s t xs = ok (wake, s', rest)
  | .above t xs rest wake, s' => m.above.step (source _) s t xs = ok (wake, s', rest)
  | .nextUp o, s' => m.up.next s = ok (o, s')
  | .nextDown o, s' => m.down.next s = ok (o, s')
  | .skipUp xs n, s' => ∃ sl, m.up.ready s = ok sl ∧ sl.val = xs ∧
      n.val ≤ xs.length ∧ m.up.skip s n = ok s'
  | .skipDown xs n, s' => ∃ sl, m.down.ready s = ok sl ∧ sl.val = xs ∧
      n.val ≤ xs.length ∧ m.down.skip s n = ok s'

def Taken (Sp : Spec A B U W D) (a : A) : Event B U W D → A → Prop
  | .below t xs rest w, a' => ∃ used, xs = used ++ rest ∧
      Sp.takeBelow a t used (decide (w = some t)) a' ∧ (w ≠ some t → w = Sp.wake a')
  | .above t xs rest w, a' => ∃ used, xs = used ++ rest ∧
      Sp.takeAbove a t used (decide (w = some t)) a' ∧ (w ≠ some t → w = Sp.wake a')
  | .nextUp o, a' => Sp.up.give a o a'
  | .nextDown o, a' => Sp.down.give a o a'
  | .skipUp xs n, a' => n.val ≤ xs.length ∧ Gives Sp.up.give a (xs.take n.val) a' ∧
      ∃ b, Gives Sp.up.give a' (xs.drop n.val) b
  | .skipDown xs n, a' => n.val ≤ xs.length ∧ Gives Sp.down.give a (xs.take n.val) a' ∧
      ∃ b, Gives Sp.down.give a' (xs.drop n.val) b

variable {m : Layer S B U W D} {Sp : Spec A B U W D} {R : S → A → Prop}

theorem call_sound (refines : Refines m Sp R) (laws : Sp.Laws) (rel : R s a)
    (inv : Sp.Inv a) (call : Called m s ev s') :
    ∃ a', Taken Sp a ev a' ∧ R s' a' ∧ Sp.Inv a' := by
  cases ev with
  | below t xs rest wake =>
    obtain ⟨w, t', rest', used, a', b', e, consumed, same, step, r, _, hw⟩ :=
      refines.below _ _ _ (source_fifo _) t s a xs xs rel inv rfl
    rw [call] at e
    simp only [ok.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    exact ⟨a', ⟨used, same ▸ fifo_suffix consumed, step, hw⟩, r, laws.inv_takeBelow inv step⟩
  | above t xs rest wake =>
    obtain ⟨w, t', rest', used, a', b', e, consumed, same, step, r, _, hw⟩ :=
      refines.above _ _ _ (source_fifo _) t s a xs xs rel inv rfl
    rw [call] at e
    simp only [ok.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    exact ⟨a', ⟨used, same ▸ fifo_suffix consumed, step, hw⟩, r, laws.inv_takeAbove inv step⟩
  | nextUp o =>
    obtain ⟨o', s'', a', e, step, r⟩ := refines.up.next s a rel
    rw [call] at e
    simp only [ok.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨a', step, r, laws.inv_giveUp inv step⟩
  | skipUp xs n =>
    obtain ⟨sl, shown, rfl, fits, skipped⟩ := call
    obtain ⟨a', step, r, tail⟩ := batch refines.up rel shown fits skipped
    exact ⟨a', ⟨fits, step, tail⟩, r, (laws.givesUp step).2 inv⟩
  | nextDown o =>
    obtain ⟨o', s'', a', e, step, r⟩ := refines.down.next s a rel
    rw [call] at e
    simp only [ok.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨a', step, r, laws.inv_giveDown inv step⟩
  | skipDown xs n =>
    obtain ⟨sl, shown, rfl, fits, skipped⟩ := call
    obtain ⟨a', step, r, tail⟩ := batch refines.down rel shown fits skipped
    exact ⟨a', ⟨fits, step, tail⟩, r, (laws.givesDown step).2 inv⟩

inductive Path (move : σ → ε → σ → Prop) : σ → List ε → σ → Prop where
  | nil : Path move s [] s
  | cons : move s e t → Path move t es u → Path move s (e :: es) u

/-- Induction removes exactly one observed call. Every intermediate abstract
state is invariant, so internal assumptions hold before the next call. -/
theorem ordered_run (refines : Refines m Sp R) (laws : Sp.Laws)
    (run : Path (Called m) s history s') (rel : R s a) (inv : Sp.Inv a) :
    ∃ a', Path (fun x e y => Taken Sp x e y ∧ Sp.Inv y) a history a' ∧ R s' a' := by
  induction run generalizing a with
  | nil => exact ⟨_, .nil, rel⟩
  | cons call _ ih =>
    obtain ⟨b, taken, r, ib⟩ := call_sound refines laws rel inv call
    obtain ⟨c, tail, r'⟩ := ih r ib
    exact ⟨c, .cons ⟨taken, ib⟩ tail, r'⟩

/-- Both constructors and refinements belong to the layers being composed.
At *every* call boundary the stack invariant includes the two mapped
histories and the two peer assumptions. Neither assumption is an input. -/
theorem stack_history
    {l : Layer L B X Y D} {u : Layer V X' U W Y'}
    {ad : stack.Adapter Ad X X' Y' Y} {f : X → X'} {g : Y' → Y}
    {S₁ : C₁ → Spec A₁ B X Y D} {S₂ : C₂ → Spec A₂ X' U W Y'}
    {new₁ : C₁ → Result (Option L)} {new₂ : C₂ → Result (Option V)}
    {R₁ : L → A₁ → Prop} {R₂ : V → A₂ → Prop}
    (start₁ : Starts new₁ S₁ R₁ valid₁) (start₂ : Starts new₂ S₂ R₂ valid₂)
    (adapter : Ad) (J : ∀ cfg : C₁ × C₂, Joint (S₁ cfg.1) (S₂ cfg.2) f g)
    (cfg : C₁ × C₂) (valid : valid₁ cfg.1 ∧ valid₂ cfg.2)
    (r₁ : Refines l (S₁ cfg.1) R₁) (r₂ : Refines u (S₂ cfg.2) R₂)
    (ra : AdapterRefines ad f g) (laws₁ : (S₁ cfg.1).Laws) (laws₂ : (S₂ cfg.2).Laws)
    (p₁ : (S₁ cfg.1).Progress) (p₂ : (S₂ cfg.2).Progress)
    (fitUp : ∀ xs, (S₁ cfg.1).GuaranteesUp xs → (S₂ cfg.2).AssumesBelow (xs.map f))
    (fitDown : ∀ ys, (S₂ cfg.2).GuaranteesDown ys → (S₁ cfg.1).AssumesAbove (ys.map g)) :
    let pair := Spec.stack (J cfg)
    ∃ s a, stackNew new₁ new₂ adapter cfg = ok (some s) ∧ pair.init a ∧ pair.Inv a ∧
      ∀ history last, Path (Called (l.stack u ad)) s history last →
        ∃ b, Path (fun x e y => Taken pair x e y ∧ pair.Inv y) a history b ∧ stackR R₁ R₂ last b := by
  obtain ⟨s, a, made, init, rel⟩ :=
    (stack_starts start₁ start₂ adapter J).related valid
  have laws := Spec.stack_laws laws₁ laws₂ fitUp fitDown (J cfg)
  exact ⟨s, a, made, init, laws.inv_init init, fun _ _ run =>
    ordered_run (stack_refines r₁ r₂ ra laws₁ laws₂ p₁ p₂ (J cfg)) laws run rel (laws.inv_init init)⟩

/-- Per-direction lists cannot express the evaluator's order. -/
theorem order_lost (q r : Nat) :
    ([Sum.inl q, Sum.inr r] : List (Sum Nat Nat)) ≠ [.inr r, .inl q] ∧
    [Sum.inl q, Sum.inr r].filterMap Sum.getLeft? = [.inr r, .inl q].filterMap Sum.getLeft? ∧
    [Sum.inl q, Sum.inr r].filterMap Sum.getRight? = [.inr r, .inl q].filterMap Sum.getRight? := by
  exact ⟨by simp, rfl, rfl⟩

#print axioms stack_history
end EndToEnd.Composition
