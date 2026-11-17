module
public import Machine
@[expose] public section

/-! The specs of the two small machines in `Example.lean` and of the stack
of three layers built from them: `Evens` under a `Slot`, joined as they are,
under another `Slot`, joined by clearing the lowest bit. `Evens` guarantees
that every byte it gives up is even. A `Slot` assumes that every byte it
takes, from below or from above, is even. Spec level only: nothing here reads
a translation. -/

open Aeneas.Std

namespace Machines.Example

/-! ## Bytes -/

def even (x : U8) : Prop := (x &&& 1#u8) = 0#u8

instance : DecidablePred even := fun x => inferInstanceAs (Decidable ((x &&& 1#u8) = 0#u8))

/-- What the adapter `Clear` does to a byte. -/
def clear (x : U8) : U8 := x &&& 254#u8

theorem clear_even (x : U8) : even (clear x) := by
  unfold even clear
  have bits : ∀ v : BitVec 8, v &&& 254#8 &&& 1#8 = 0#8 := by
    intro v
    rw [BitVec.and_assoc]
    have low : (254#8 &&& 1#8 : BitVec 8) = 0#8 := by decide
    rw [low]
    simp
  have h : (x &&& 254#u8 &&& 1#u8).bv = (0#u8).bv := by
    simp only [UScalar.bv_and]
    exact bits x.bv
  cases hx : (x &&& 254#u8 &&& 1#u8) with
  | mk v =>
    rw [hx] at h
    simp only at h
    subst h
    rfl

/-! ## A holder of one byte each way -/

/-- The spec state of a machine that holds at most one byte going up and
one going down. -/
structure Held where
  trace : Trace U8 U8 U8 U8
  up : Option U8
  down : Option U8

def natRank : Rank Nat := ⟨(· < ·), Nat.lt_wfRel.wf, Nat.lt_trans⟩

/-- A step from below takes one byte when the upward place is empty, and
keeps it if `keep` says so. -/
def takeUp (keep : U8 → Bool) (a : Held) (xs : List U8) (did : Bool) (a' : Held) : Prop :=
  (xs = [] ∧ did = false ∧ a' = a) ∨
  ∃ x, xs = [x] ∧ did = true ∧ a.up = none ∧
    a' = { a with trace := { a.trace with below := a.trace.below ++ [x] }
                  up := if keep x then some x else none }

/-- A step from above takes one byte when the downward place is empty. -/
def takeDown (a : Held) (ws : List U8) (did : Bool) (a' : Held) : Prop :=
  (ws = [] ∧ did = false ∧ a' = a) ∨
  ∃ x, ws = [x] ∧ did = true ∧ a.down = none ∧
    a' = { a with trace := { a.trace with above := a.trace.above ++ [x] }, down := some x }

/-- A pull upward gives the byte in the upward place, if any, and empties it. -/
def upOut : Outlet Held U8 where
  K := Nat
  rank := natRank
  measure a := if a.up.isSome then 1 else 0
  give a o a' := o = a.up ∧
    a' = { a with trace := { a.trace with up := a.trace.up ++ a.up.toList }, up := none }
  some_lt := by
    rintro a _ x ⟨e, rfl⟩
    show (if (none : Option U8).isSome then 1 else 0) < (if a.up.isSome then 1 else 0)
    simp [← e]
  none_le := by
    rintro a _ ⟨e, rfl⟩
    show natRank.le (if (none : Option U8).isSome then 1 else 0) (if a.up.isSome then 1 else 0)
    rw [← e]
    exact Or.inr rfl

/-- A pull downward gives the byte in the downward place, if any, and
empties it. -/
def downOut : Outlet Held U8 where
  K := Nat
  rank := natRank
  measure a := if a.down.isSome then 1 else 0
  give a o a' := o = a.down ∧
    a' = { a with trace := { a.trace with down := a.trace.down ++ a.down.toList }, down := none }
  some_lt := by
    rintro a _ x ⟨e, rfl⟩
    show (if (none : Option U8).isSome then 1 else 0) < (if a.down.isSome then 1 else 0)
    simp [← e]
  none_le := by
    rintro a _ ⟨e, rfl⟩
    show natRank.le (if (none : Option U8).isSome then 1 else 0) (if a.down.isSome then 1 else 0)
    rw [← e]
    exact Or.inr rfl

/-- `Evens`: going up it keeps only even bytes. -/
def evensSpec : Spec Held U8 U8 U8 U8 where
  init a := a = ⟨⟨[], [], [], []⟩, none, none⟩
  Inv a := (∀ x ∈ a.trace.up, even x) ∧ ∀ x, a.up = some x → even x
  takeBelow a _ := takeUp (fun x => decide (even x)) a
  takeAbove a _ := takeDown a
  roomBelow a := a.up = none
  roomAbove a := a.down = none
  wake _ := none
  pending _ _ := False
  spent _ := False
  sameButClock := Eq
  up := upOut
  down := downOut
  trace a := a.trace
  AssumesBelow _ := True
  AssumesAbove _ := True
  GuaranteesUp tr := ∀ x ∈ tr, even x
  GuaranteesDown _ := True

/-- `Slot`: it keeps every byte, and assumes it only ever takes even ones. -/
def slotSpec : Spec Held U8 U8 U8 U8 where
  init a := a = ⟨⟨[], [], [], []⟩, none, none⟩
  Inv a := (∀ x, a.up = some x → x ∈ a.trace.below) ∧ ∀ x, a.down = some x → x ∈ a.trace.above
  takeBelow a _ := takeUp (fun _ => true) a
  takeAbove a _ := takeDown a
  roomBelow a := a.up = none
  roomAbove a := a.down = none
  wake _ := none
  pending _ _ := False
  spent _ := False
  sameButClock := Eq
  up := upOut
  down := downOut
  trace a := a.trace
  AssumesBelow tr := ∀ x ∈ tr, even x
  AssumesAbove tr := ∀ x ∈ tr, even x
  GuaranteesUp _ := True
  GuaranteesDown _ := True

theorem evens_laws : evensSpec.Laws where
  init_trace h := by subst h; rfl
  takeBelow := by
    rintro a now xs did a' (⟨rfl, -, rfl⟩ | ⟨x, rfl, -, -, rfl⟩) <;> simp [evensSpec]
  takeAbove := by
    rintro a now ws did a' (⟨rfl, -, rfl⟩ | ⟨x, rfl, -, -, rfl⟩) <;> simp [evensSpec]
  giveUp := by rintro a o a' ⟨rfl, rfl⟩; rfl
  giveDown := by rintro a o a' ⟨rfl, rfl⟩; rfl
  inv_init h := by
    subst h
    exact ⟨fun _ m => (by cases m), fun _ m => (by cases m)⟩
  inv_takeBelow := by
    rintro a now xs did a' ⟨hs, hh⟩ (⟨-, -, rfl⟩ | ⟨x, -, -, -, rfl⟩)
    · exact ⟨hs, hh⟩
    · refine ⟨hs, fun y hy => ?_⟩
      by_cases ev : even x
      · simp only [ev, decide_true, ↓reduceIte, Option.some.injEq] at hy
        exact hy ▸ ev
      · simp [ev] at hy
  inv_takeAbove := by
    rintro a now ws did a' ⟨hs, hh⟩ (⟨-, -, rfl⟩ | ⟨x, -, -, -, rfl⟩)
    · exact ⟨hs, hh⟩
    · exact ⟨hs, hh⟩
  inv_giveUp := by
    rintro a o a' ⟨hs, hh⟩ ⟨-, rfl⟩
    refine ⟨fun y hy => ?_, fun y hy => (by cases hy)⟩
    rcases List.mem_append.mp hy with hy | hy
    · exact hs y hy
    · cases e : a.up with
      | none => simp [e] at hy
      | some z =>
        simp only [e, Option.toList_some, List.mem_singleton] at hy
        exact hy ▸ hh _ e
  inv_giveDown := by
    rintro a o a' ⟨hs, hh⟩ ⟨-, rfl⟩
    exact ⟨hs, hh⟩
  guarantees h := ⟨h.1, trivial⟩

theorem slot_laws : slotSpec.Laws where
  init_trace h := by subst h; rfl
  takeBelow := by
    rintro a now xs did a' (⟨rfl, -, rfl⟩ | ⟨x, rfl, -, -, rfl⟩) <;> simp [slotSpec]
  takeAbove := by
    rintro a now ws did a' (⟨rfl, -, rfl⟩ | ⟨x, rfl, -, -, rfl⟩) <;> simp [slotSpec]
  giveUp := by rintro a o a' ⟨rfl, rfl⟩; rfl
  giveDown := by rintro a o a' ⟨rfl, rfl⟩; rfl
  inv_init h := by
    subst h
    exact ⟨fun _ m => (by cases m), fun _ m => (by cases m)⟩
  inv_takeBelow := by
    rintro a now xs did a' ⟨hu, hd⟩ (⟨-, -, rfl⟩ | ⟨x, -, -, -, rfl⟩)
    · exact ⟨hu, hd⟩
    · refine ⟨fun y hy => ?_, hd⟩
      simp only [↓reduceIte, Option.some.injEq] at hy
      exact hy ▸ List.mem_append_right _ (List.mem_singleton.mpr rfl)
  inv_takeAbove := by
    rintro a now ws did a' ⟨hu, hd⟩ (⟨-, -, rfl⟩ | ⟨x, -, -, -, rfl⟩)
    · exact ⟨hu, hd⟩
    · refine ⟨hu, fun y hy => ?_⟩
      simp only [Option.some.injEq] at hy
      exact hy ▸ List.mem_append_right _ (List.mem_singleton.mpr rfl)
  inv_giveUp := by
    rintro a o a' ⟨hu, hd⟩ ⟨-, rfl⟩
    exact ⟨fun y hy => (by cases hy), hd⟩
  inv_giveDown := by
    rintro a o a' ⟨hu, hd⟩ ⟨-, rfl⟩
    exact ⟨hu, fun y hy => (by cases hy)⟩
  guarantees _ := ⟨trivial, trivial⟩

/-! ## Both machines are calm

The rank is the upward place, then the downward place. A step from above
only fills the downward place. -/

def occupied (o : Option U8) : Nat := if o.isSome then 1 else 0

theorem lex_same {p : Prop} (x : Nat × Nat) (h : ¬ p) : (Rank.lex natRank natRank).Falls p x x :=
  Rank.Falls.same _ x h

/-- Emptying a place lowers its count if it held a byte. -/
theorem emptied (o : Option U8) : natRank.Falls (o.isSome = true) (occupied none) (occupied o) := by
  cases o with
  | none => exact Rank.Falls.same _ _ (by simp)
  | some x => exact Rank.Falls.of_lt (show (0 : Nat) < 1 by decide)

/-- A spec whose steps and pulls are the holder's is calm. -/
def heldCalm (Sp : Spec Held U8 U8 U8 U8) (keep : U8 → Bool)
    (hb : ∀ a now, Sp.takeBelow a now = takeUp keep a)
    (ha : ∀ a now, Sp.takeAbove a now = takeDown a)
    (hu : Sp.up = upOut) (hd : Sp.down = downOut) : Calm Sp where
  Kup := Nat
  Krest := Nat
  rup := natRank
  rrest := natRank
  up a := occupied a.up
  rest a := occupied a.down
  takeBelow := by
    intro a now did a' h
    rw [hb] at h
    rcases h with ⟨-, rfl, rfl⟩ | ⟨x, e, -⟩
    · exact lex_same _ (by simp)
    · cases e
  takeAbove := by
    intro a now did a' h
    rw [ha] at h
    rcases h with ⟨-, rfl, rfl⟩ | ⟨x, e, -⟩
    · exact lex_same _ (by simp)
    · cases e
  above_up := by
    intro a now ws did a' h
    rw [ha] at h
    rcases h with ⟨-, -, rfl⟩ | ⟨x, -, -, -, rfl⟩ <;> exact Or.inr rfl
  giveUp := by
    intro a o a' h
    rw [hu] at h
    obtain ⟨rfl, rfl⟩ := h
    have fall := emptied a.up
    exact ⟨Rank.lex_le fall.1 (fun _ => Or.inr rfl), fun s => Rank.lex_lt_of_fst (fall.2 s)⟩
  giveUp_up := by
    intro a x a' h
    rw [hu] at h
    obtain ⟨e, rfl⟩ := h
    exact (emptied a.up).2 (by simp [← e])
  giveDown := by
    intro a o a' h
    rw [hd] at h
    obtain ⟨rfl, rfl⟩ := h
    have fall := emptied a.down
    exact ⟨Rank.lex_le (Or.inr rfl) (fun _ => fall.1),
      fun s => Rank.lex_lt_of_snd rfl (fall.2 s)⟩

def evensCalm : Calm evensSpec :=
  heldCalm evensSpec _ (fun _ _ => rfl) (fun _ _ => rfl) rfl rfl

def slotCalm : Calm slotSpec :=
  heldCalm slotSpec _ (fun _ _ => rfl) (fun _ _ => rfl) rfl rfl

/-! ## The stack of three layers -/

/-- `Evens` under a `Slot`, joined as they are. -/
def twoSpec : Spec (Held × Held) U8 U8 U8 U8 :=
  Spec.stack (evensCalm.joint id id slotCalm)

def twoCalm : Calm twoSpec := evensCalm.stack id id slotCalm

/-- That pair under another `Slot`, joined by `clear` both ways. -/
def threeSpec : Spec ((Held × Held) × Held) U8 U8 U8 U8 :=
  Spec.stack (twoCalm.joint clear clear slotCalm)

/-- The lower join fits: `Evens` gives only even bytes up, which is what the
`Slot` above it assumes. -/
theorem two_laws : twoSpec.Laws :=
  Spec.stack_laws evens_laws slot_laws (fun tr h x hx => h x (by simpa using hx))
    (fun _ _ => trivial) _

/-- The upper join fits: whatever crosses it has passed through `clear`. -/
theorem three_laws : threeSpec.Laws :=
  Spec.stack_laws two_laws slot_laws
    (fun tr _ x hx => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
      exact clear_even y)
    (fun tr _ x hx => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
      exact clear_even y) _

/-- In every state the stack's spec reaches, each byte the middle layer
holds, going either way, and the byte the top layer holds going up, is even. -/
theorem three_holds_evens {a : (Held × Held) × Held} (h : threeSpec.Inv a) :
    (∀ x, a.1.2.up = some x → even x) ∧ (∀ x, a.1.2.down = some x → even x) ∧
    (∀ x, a.2.up = some x → even x) := by
  obtain ⟨⟨-, mid, -, -, midBelow, -⟩, top, -, -, topBelow, midAbove⟩ := h
  exact ⟨fun x hx => midBelow x (mid.1 x hx), fun x hx => midAbove x (mid.2 x hx),
    fun x hx => topBelow x (top.1 x hx)⟩

/-! Construction has a finite witness too. Its configuration selects
filtering; its entire stored state consists of two optional bytes. Traces
remain in the spec state and do not have to be stored by the witness. -/

def holderNew (_ : Bool) : Result (Option (Option U8 × Option U8)) :=
  .ok (some (none, none))

def holderSpec (filter : Bool) : Spec Held U8 U8 U8 U8 :=
  if filter then evensSpec else slotSpec

def holderR (s : Option U8 × Option U8) (a : Held) : Prop :=
  s.1 = a.up ∧ s.2 = a.down

theorem holder_starts : Starts holderNew holderSpec holderR (fun _ => True) := by
  intro filter
  refine ⟨some (none, none), rfl, ⟨⟨⟨[], [], [], []⟩, none, none⟩, ?_, rfl, rfl⟩⟩
  cases filter <;> rfl

/-- The finite holder accepts an actual byte and gives it upward. The
configuration is valid and its initial relation is inhabited. -/
theorem holder_delivers :
    ∃ s a a' a'', holderNew false = .ok (some s) ∧
      (holderSpec false).init a ∧ holderR s a ∧
      (holderSpec false).takeBelow a 0#u64 [2#u8] true a' ∧
      (holderSpec false).up.give a' (some 2#u8) a'' ∧
      a''.trace.up = [2#u8] := by
  let a : Held := ⟨⟨[], [], [], []⟩, none, none⟩
  let a' : Held := ⟨⟨[2#u8], [], [], []⟩, some 2#u8, none⟩
  let a'' : Held := ⟨⟨[2#u8], [2#u8], [], []⟩, none, none⟩
  exact ⟨(none, none), a, a', a'', rfl, rfl, ⟨rfl, rfl⟩,
    Or.inr ⟨2#u8, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩

theorem holder_rejects_empty_relation :
    ¬ Starts holderNew holderSpec (fun _ _ => False) (fun _ => True) := by
  intro h
  obtain ⟨s, a, -, -, related⟩ := h.related (cfg := false) trivial
  exact related

#print axioms holder_starts
#print axioms holder_delivers
#print axioms holder_rejects_empty_relation

theorem holder_over_laws : (slotSpec.over clear clear clear clear).Laws :=
  Spec.over_laws slot_laws clear clear clear clear

theorem holder_over_starts :
    Starts holderNew (fun filter => (holderSpec filter).over clear clear clear clear)
      (fun s a => s.1.map clear = a.1.up ∧ s.2.map clear = a.1.down)
      (fun _ => True) := by
  intro filter
  refine ⟨some (none, none), rfl,
    (⟨⟨[], [], [], []⟩, none, none⟩, ⟨[], [], [], []⟩), ⟨?_, rfl⟩, rfl, rfl⟩
  cases filter <;> rfl

/-- Conversion can identify two bytes while keeping their actual boundary
histories distinct. The finite holder gives the same byte it took. -/
theorem holder_over_delivers :
    clear 2#u8 = clear 3#u8 ∧
    ∃ a a' a'',
      (slotSpec.over clear clear clear clear).init a ∧
      (slotSpec.over clear clear clear clear).takeBelow a 0#u64 [3#u8] true a' ∧
      (slotSpec.over clear clear clear clear).up.give a' (some 3#u8) a'' ∧
      a''.2.up = [3#u8] ∧ a''.1.trace.up = [2#u8] := by
  have converts : clear 3#u8 = 2#u8 := by decide
  refine ⟨by decide, ?_⟩
  let a : Held := ⟨⟨[], [], [], []⟩, none, none⟩
  let a' : Held := ⟨⟨[2#u8], [], [], []⟩, some 2#u8, none⟩
  let a'' : Held := ⟨⟨[2#u8], [2#u8], [], []⟩, none, none⟩
  refine ⟨(a, ⟨[], [], [], []⟩), (a', ⟨[3#u8], [], [], []⟩),
    (a'', ⟨[3#u8], [3#u8], [], []⟩), ⟨rfl, rfl⟩, ?_, ?_, rfl, rfl⟩
  · exact ⟨Or.inr ⟨2#u8, by simp [converts], rfl, rfl, rfl⟩, rfl⟩
  · exact ⟨⟨by simp [converts, a'], rfl⟩, rfl⟩

#print axioms holder_over_laws
#print axioms holder_over_starts
#print axioms holder_over_delivers

/-- A pair with no external room or output may still have work on its
internal seam. A blocked law must account for that work before requiring
an external output or permanent exhaustion. -/
theorem stack_blocked_can_work :
    ∃ a : Held × Held, twoSpec.Inv a ∧ a.1.up ≠ none ∧
      (¬ ∃ x a', twoSpec.up.give a (some x) a') ∧
      (¬ ∃ x a', twoSpec.down.give a (some x) a') ∧
      ∃ a', (evensSpec.talkUp slotSpec id id).round 0#u64 a [] true a' := by
  let lower : Held := ⟨⟨[4#u8], [], [], []⟩, some 4#u8, none⟩
  let upper : Held := ⟨⟨[], [], [], []⟩, none, none⟩
  let drained : Held := ⟨⟨[4#u8], [4#u8], [], []⟩, none, none⟩
  let received : Held := ⟨⟨[4#u8], [], [], []⟩, some 4#u8, none⟩
  refine ⟨(lower, upper), ?_, by simp [lower], ?_, ?_, (drained, received), ?_⟩
  · have four : even 4#u8 := by decide
    simpa [twoSpec, Spec.stack, Spec.stackInv, evensSpec, slotSpec, lower, upper] using four
  · rintro ⟨x, a', u', ⟨e, -⟩, -⟩
    cases e
  · rintro ⟨x, a', l', ⟨e, -⟩, -⟩
    cases e
  · exact ⟨lower, false, [4#u8], drained, true, received, [], false,
      Or.inl ⟨rfl, rfl, rfl⟩,
      Gives.some ⟨some 4#u8, ⟨rfl, rfl⟩, rfl⟩ (Gives.nil drained),
      Or.inr ⟨4#u8, rfl, rfl, rfl, rfl⟩,
      Gives.none ⟨none, ⟨rfl, rfl⟩, rfl⟩ (Gives.nil received),
      Or.inl ⟨rfl, rfl, rfl⟩, rfl⟩

#print axioms stack_blocked_can_work

/-! A finite transition witness with real timer work. At tick one a byte
held upward is returned downward, when that output place is free. -/

def echoPending (a : Held) (now : U64) : Prop :=
  a.up ≠ none ∧ a.down = none ∧ 1#u64 ≤ now

instance (a : Held) (now : U64) : Decidable (echoPending a now) :=
  inferInstanceAs (Decidable (a.up ≠ none ∧ a.down = none ∧ 1#u64 ≤ now))

def echoTick (a : Held) (now : U64) (did : Bool) (a' : Held) : Prop :=
  if echoPending a now then did = true ∧ a' = { a with up := none, down := a.up }
  else did = false ∧ a' = a

def echoTransition (a : Held) (input : Sum U8 U8) (out : List U8) (a' : Held) : Prop :=
  out = [] ∧ match input with
    | .inl x => a' = { a with trace := { a.trace with below := a.trace.below ++ [x] }, up := some x }
    | .inr x => a' = { a with trace := { a.trace with above := a.trace.above ++ [x] }, down := some x }

def echoSpec : Spec Held U8 U8 U8 U8 :=
  Spec.ofTransitions echoTransition (fun _ => Sum.inl) (fun _ => Sum.inr) echoTick
    (fun a => a = ⟨⟨[], [], [], []⟩, none, none⟩) (fun _ => True)
    (fun a => a.up = none) (fun a => a.down = none)
    (fun a => if a.up.isSome && a.down.isNone then some 1#u64 else none)
    echoPending (fun _ => False) Eq upOut downOut Held.trace
    (fun _ => True) (fun _ => True) (fun _ => True) (fun _ => True)

theorem echo_tick_trace {a a' : Held} {now : U64} {did : Bool} (h : echoTick a now did a') :
    a'.trace = a.trace := by
  unfold echoTick at h
  split at h <;> obtain ⟨_, rfl⟩ := h <;> rfl

theorem echo_quiet {a a' : Held} {now : U64} (h : echoTick a now false a') : a = a' := by
  unfold echoTick at h
  split at h
  · cases h.1
  · exact h.2.symm

theorem echo_laws : echoSpec.Laws where
  init_trace h := by subst h; rfl
  takeBelow := by
    intro a now xs did a' h
    induction h with
    | done h => simpa [echoSpec, Spec.ofTransitions] using echo_tick_trace h
    | @take a a₁ a' x xs did room step rest ih =>
      obtain ⟨_, rfl⟩ := step
      simpa [echoSpec, Spec.ofTransitions, List.append_assoc] using ih
  takeAbove := by
    intro a now xs did a' h
    induction h with
    | done h => simpa [echoSpec, Spec.ofTransitions] using echo_tick_trace h
    | @take a a₁ a' x xs did room step rest ih =>
      obtain ⟨_, rfl⟩ := step
      simpa [echoSpec, Spec.ofTransitions, List.append_assoc] using ih
  giveUp := by rintro a o a' ⟨rfl, rfl⟩; rfl
  giveDown := by rintro a o a' ⟨rfl, rfl⟩; rfl
  inv_init _ := trivial
  inv_takeBelow _ _ := trivial
  inv_takeAbove _ _ := trivial
  inv_giveUp _ _ := trivial
  inv_giveDown _ _ := trivial
  guarantees _ := ⟨trivial, trivial⟩

theorem echo_progress : echoSpec.Progress where
  blocked := by
    intro a _ blocked
    rcases blocked with up | down
    · cases e : a.up with
      | none => exact False.elim (up e)
      | some x => exact Or.inl ⟨x, _, e.symm, rfl⟩
    · cases e : a.down with
      | none => exact False.elim (down e)
      | some x => exact Or.inr (Or.inl ⟨x, _, e.symm, rfl⟩)
  works := by
    intro a now a' _ pending
    change echoPending a now at pending
    constructor <;> intro h
    all_goals
      have tick := (Spec.Takes.quiet h).2
      simp [echoTick, pending] at tick
  quiet := by
    rintro a now a' (h | h)
    · exact echo_quiet (Spec.Takes.quiet h).2
    · exact echo_quiet (Spec.Takes.quiet h).2

theorem echo_starts : Starts holderNew (fun _ => echoSpec) holderR (fun _ => True) := by
  intro cfg
  exact ⟨some (none, none), rfl, ⟨⟨⟨[], [], [], []⟩, none, none⟩, rfl, rfl, rfl⟩⟩

/-- All laws hold together, with two optional bytes of implementation state. -/
theorem echo_satisfiable : echoSpec.Laws ∧ echoSpec.Progress ∧
    Starts holderNew (fun _ => echoSpec) holderR (fun _ => True) :=
  ⟨echo_laws, echo_progress, echo_starts⟩

/-- A real input arms the wake, then an input-free step does the work and
the neighbor pulls the returned byte. -/
theorem echo_delivers :
    ∃ a b c d, echoSpec.init a ∧
      echoSpec.takeBelow a 0#u64 [4#u8] true b ∧ echoSpec.wake b = some 1#u64 ∧
      echoSpec.pending b 1#u64 ∧ echoSpec.takeBelow b 1#u64 [] true c ∧
      echoSpec.down.give c (some 4#u8) d ∧ d.down = none := by
  let a : Held := ⟨⟨[], [], [], []⟩, none, none⟩
  let b : Held := ⟨⟨[4#u8], [], [], []⟩, some 4#u8, none⟩
  let c : Held := ⟨b.trace, none, some 4#u8⟩
  refine ⟨a, b, c, _, rfl, .take (did := false) rfl ⟨rfl, rfl⟩ (.done ?_), rfl, ?_, .done ?_, ⟨rfl, rfl⟩, rfl⟩
  · simp [echoTick, echoPending, a, b]
  · change echoPending b 1#u64
    decide
  · simp [echoTick, echoPending, b, c]

/-- A full output place prevents taking even an otherwise valid input. -/
theorem echo_refuses_without_room :
    ∀ a a' now xs did, a.up ≠ none →
      echoSpec.takeBelow a now xs did a' → xs = [] := by
  intro a a' now xs did full h
  cases h with
  | done => rfl
  | take room => exact False.elim (full room)

#print axioms echo_satisfiable
#print axioms echo_delivers
#print axioms echo_refuses_without_room

theorem echo_over_satisfiable :
    (echoSpec.over id id id id).Laws ∧ (echoSpec.over id id id id).Progress ∧
      Starts holderNew (fun _ => echoSpec.over id id id id)
        (fun s a => holderR s a.1) (fun _ => True) := by
  refine ⟨Spec.over_laws echo_laws id id id id,
    Spec.over_progress echo_progress id id (fun _ o _ _ _ => ⟨o, rfl⟩)
      (fun _ o _ _ _ => ⟨o, rfl⟩) id id, ?_⟩
  intro cfg
  exact ⟨some (none, none), rfl,
    (⟨⟨[], [], [], []⟩, none, none⟩, ⟨[], [], [], []⟩), ⟨rfl, rfl⟩, rfl, rfl⟩

theorem echo_over_delivers :
    ∃ a b c d, (echoSpec.over id id id id).init a ∧
      (echoSpec.over id id id id).takeBelow a 0#u64 [4#u8] true b ∧
      (echoSpec.over id id id id).wake b = some 1#u64 ∧
      (echoSpec.over id id id id).pending b 1#u64 ∧
      (echoSpec.over id id id id).takeBelow b 1#u64 [] true c ∧
      (echoSpec.over id id id id).down.give c (some 4#u8) d ∧ d.2.down = [4#u8] := by
  obtain ⟨a, b, c, d, init, take, wake, pending, work, give, _⟩ := echo_delivers
  exact ⟨(a, ⟨[], [], [], []⟩), (b, ⟨[4#u8], [], [], []⟩),
    (c, ⟨[4#u8], [], [], []⟩), (d, ⟨[4#u8], [], [], [4#u8]⟩),
    ⟨init, rfl⟩, ⟨by simpa using take, rfl⟩, wake, pending, ⟨work, rfl⟩,
    ⟨give, rfl⟩, rfl⟩

#print axioms echo_over_satisfiable
#print axioms echo_over_delivers

/-- A zero-round run cannot stand for a completed step when the stack has
an enabled transfer between its machines. -/
theorem stack_progress_rejects_empty_run : ¬ twoSpec.Progress := by
  intro progress
  let lower : Held := ⟨⟨[4#u8], [], [], []⟩, some 4#u8, none⟩
  let upper : Held := ⟨⟨[], [], [], []⟩, none, none⟩
  have inv : twoSpec.Inv (lower, upper) := by
    have four : even 4#u8 := by decide
    simpa [twoSpec, Spec.stack, Spec.stackInv, evensSpec, slotSpec, lower, upper] using four
  have pending : twoSpec.pending (lower, upper) 0#u64 := by
    exact Or.inr (Or.inr (Or.inl ⟨4#u8, _, ⟨rfl, rfl⟩, rfl⟩))
  exact (progress.works inv pending).1 (.nil (lower, upper))

#print axioms stack_progress_rejects_empty_run

end Machines.Example
