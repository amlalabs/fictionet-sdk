module
public import FictionetCore
public import LayerRfc
@[expose] public section

/-! # Layers of calls joined: `Chain` and `Pair`

`LayerRfc.lean` says what it is for one layer of calls to meet its RFC
spec (`Calls.MeetsRfc`). This file joins layers by the translated `Chain`
and `Pair` of `core/src/layer.rs`, with nothing about any named pair of
protocols. No spec or theorem here relates two RFC specs: each part keeps
its own (`Calls.Kept`), and the parts meet only in the items the calls
pass between them, which the joins pass on unchanged (the adapter is the
identity: the range of octets a lower layer hands up is what the upper
layer takes, the unit an upper layer writes is what the lower layer
takes).

**What the joins need of a part (`Lawful`, `Answers`).** The item-level
half of `Calls.MeetsRfc`: every call returns, and what crossed grows by what
the call passed (`MeetsRfc.lawful`); and, of a part with a layer above it
inside a join, that a refusal of what it handed up is taken
(`MeetsRfc.answers`).

**A chain (`chain_lawful`).** `Chain lower upper` keeps `ChainInv`: each
part keeps its own invariant over what crossed its own sides, and the two
are `Linked`: what the lower layer handed up is what the upper layer took
from below, and what the lower layer took from above is what the upper
layer handed down, refusals included. With calls nothing is in transit, so
both are equalities. The chain's own sides are the lower layer's below and
down and the upper layer's up and above.

**A pair (`pair_lawful`).** `Pair first second` keeps `PairInv`: what
crossed the pair's sides is a `Merge` of what crossed each layer's, each
layer's items in its own order, and every item taken from below went to
the layer its number names (`Number`), the first layer when both carry it,
or was refused with `Neither` when neither does. So each upper layer
receives exactly the items whose number is its own (`Merge.belows_first`,
`Merge.belows_second`); which number means which protocol is the lower
layer's RFC rule, not the join's.

**Whole stacks (`chain_reach_joined`, `chain_pair_reach_joined`,
`stack_reach_joined`).** From the per-layer `Calls.MeetsRfc` alone, every
state the calls bring a chain to, from layers just built, has each part's
log allowed by its own RFC spec, taking exactly what crossed its sides,
read, and making exactly what it handed over (`Calls.Kept`), with adjacent
parts `Linked`: `Joined` and `JoinedPair` package it. `Joined.up` and
`Joined.down` read it in RFC terms: what the upper part's events took from
below is its reading of the very items the lower part's events made up,
and the same down.

**The shape of the four-layer stack.** `stack_reach_joined` is the full
join for `Chain l₁ (Chain l₂ (Pair u₁ u₂))`. The interface
(`net/src/iface.rs`) builds `Chain (Chain l₁ l₂) (Pair u₁ u₂)`, which does
not keep it: a `Chain` answers a refusal from above it by doing nothing
(`Chain::refused` in `core/src/layer.rs`, `chain_refused_keeps`), so when
the pair refuses an arrival (an upper layer's refusal, or its own
`Neither`), `arrive_through` hands that refusal to `Chain l₁ l₂`, and `l₂`
never takes it. `iface_reach_joined` states what that shape keeps: every
part meets its own RFC spec and every join holds, except that what `l₂`
took from above is only the units the pair handed down (`units`), its
refusals dropped. A `Chain` as the lower layer of a join passes only units
(`chain_refuses_units`); `chain_lawful_by` joins by any such `Pass`.
-/

open Aeneas Aeneas.Std Result
open fictionet_core

namespace Machines
namespace Calls

/-! ## What the joins need of a part -/

section Contract

variable {S Bl Ab Rq Rd Rf Ur : Type}

/-- Every call of `m` returns, and from a state `Inv` relates to what
crossed `h`, it brings the layer to a state `Inv` relates to `h` grown by
what the call passed; lengths answered are at most `bound`. -/
structure Lawful (m : layer.Layer S Bl Ab Rq Rd Rf Ur) (bound : Nat)
    (Inv : S → List (Ev Bl Ab Rq Ur Rd Rf) → Prop) : Prop where
  arrive : ∀ {s h} (now : U64) (b : Bl) (o : Slice U8), Inv s h →
    ∃ a s', m.arrive s now b o = ok (a, s') ∧ Fits o.val a ∧
      Inv s' (h ++ .below b o.val :: answer o.val a)
  header : ∀ {s h} (rq : Rq), Inv s h → ∃ o, m.header s rq = ok o ∧
    ∀ hd, o = some hd → hd.len.val ≤ bound ∧
      ∀ (now : U64) (out : Slice U8), hd.len.val ≤ out.length →
        ∃ s' out', m.wrap s now rq out = ok (s', out') ∧ out'.length = out.length ∧
          out'.val.drop hd.len.val = out.val.drop hd.len.val ∧
          Inv s' (h ++ [.above (.unit rq (out.val.drop hd.len.val)),
            .down (.unit hd.requested out'.val)])
  want : ∀ {s h} (now : U64) (rq : Rq), Inv s h → ∃ s', m.want s now rq = ok s' ∧ Inv s' h
  prepare : ∀ {s h} (now : U64), Inv s h → ∃ o s', m.prepare s now = ok (o, s') ∧ Inv s' h ∧
    ∀ hd, o = some hd → hd.len.val ≤ bound ∧ ∀ out : Slice U8, out.length = hd.len.val →
      ∃ s'' out', m.emit s' now out = ok (s'', out') ∧ out'.length = hd.len.val ∧
        Inv s'' (h ++ [.down (.unit hd.requested out'.val)])
  wake : ∀ {s h}, Inv s h → ∃ w, m.wake s = ok w

/-- Right after an arrival `m` handed up, a refusal of it from above, with
the same arguments, returns and is taken as an input from above. -/
structure Answers (m : layer.Layer S Bl Ab Rq Rd Rf Ur)
    (Inv : S → List (Ev Bl Ab Rq Ur Rd Rf) → Prop) : Prop where
  refused : ∀ {s h s'} (now : U64) (b : Bl) (o : Slice U8) (rg : layer.Range Ab) (why : Ur),
    Inv s h → m.arrive s now b o = ok (.Up rg, s') → ∃ s'', m.refused s' now b o why = ok s'' ∧
      Inv s'' (h ++ [.below b o.val, .up rg.said (o.val.slice rg.start.val rg.end.val),
        .above (.refusal why)])

variable {E B U W D : Type} {m : layer.Layer S Bl Ab Rq Rd Rf Ur} {r : Rfc E B U W D}
  {rd : Reading B U W D (Bl × List U8) (Ab × List U8) (Item Rq Ur) (Item Rd Rf)} {bound : Nat}
  {Rel : S → List E → List (Ev Bl Ab Rq Ur Rd Rf) → Prop}

/-- A layer that meets its RFC spec is lawful on the states related to
some log. -/
theorem MeetsRfc.lawful (hm : MeetsRfc m r rd bound id Rel) :
    Lawful m bound (fun s h => ∃ l, Rel s l h) where
  arrive := by
    rintro s h now b o ⟨l, rel⟩
    obtain ⟨a, s', es, e, f, r', -⟩ := hm.arrive now b o rel
    exact ⟨a, s', e, f, _, r'⟩
  header := by
    rintro s h rq ⟨l, rel⟩
    obtain ⟨o, e, k, -⟩ := hm.header rq rel
    refine ⟨o, e, fun hd ho => ?_⟩
    obtain ⟨bd, k⟩ := k hd ho
    refine ⟨bd, fun now out hl => ?_⟩
    obtain ⟨s', out', es, ew, l', d', r', -⟩ := k now out hl
    exact ⟨s', out', ew, l', d', _, r'⟩
  want := by
    rintro s h now rq ⟨l, rel⟩
    obtain ⟨s', es, e, r', -⟩ := hm.want now rq rel
    exact ⟨s', e, _, r'⟩
  prepare := by
    rintro s h now ⟨l, rel⟩
    obtain ⟨o, s', es, e, r', -, k, -⟩ := hm.prepare now rel
    refine ⟨o, s', e, ⟨_, r'⟩, fun hd ho => ?_⟩
    obtain ⟨bd, -, k⟩ := k hd ho
    refine ⟨bd, fun out hl => ?_⟩
    obtain ⟨s'', out', es', ee, l', r'', -⟩ := k out hl
    exact ⟨s'', out', ee, l', _, r''⟩
  wake := by
    rintro s h ⟨l, rel⟩
    obtain ⟨w, e, -⟩ := hm.wake rel
    exact ⟨w, e⟩

/-- A layer that meets its RFC spec takes a refusal of what it handed up. -/
theorem MeetsRfc.answers (hm : MeetsRfc m r rd bound id Rel) :
    Answers m (fun s h => ∃ l, Rel s l h) where
  refused := by
    rintro s h s' now b o rg why ⟨l, rel⟩ ea
    obtain ⟨a, s₁, es, e, -, -, -, -, k⟩ := hm.arrive now b o rel
    rw [ea] at e
    simp only [ok.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    obtain ⟨s'', es', er, r'', -⟩ := k rg rfl why
    exact ⟨s'', er, _, by simpa [answer] using r''⟩

end Contract

/-! ## Facts about the translated slices and lengths -/

section Facts

theorem spec_ok {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

theorem usize_add {x y : Usize} (h : x.val + y.val ≤ Usize.max) :
    ∃ z, x + y = ok z ∧ z.val = x.val + y.val :=
  spec_ok (Usize.add_spec h)

theorem index_range (o : Slice U8) (a b : Usize) (h : a.val ≤ b.val ∧ b.val ≤ o.length) :
    ∃ sub : Slice U8, core.slice.index.SliceIndexRangeUsizeSlice.index { start := a, «end» := b } o =
      ok sub ∧ sub.val = o.val.slice a.val b.val := by
  unfold core.slice.index.SliceIndexRangeUsizeSlice.index
  split_ifs with c
  · exact ⟨_, rfl, by simp⟩
  · exact absurd ⟨by scalar_tac, by scalar_tac⟩ c

theorem index_from (out : Slice U8) (n : Usize) (h : n.val ≤ out.length) :
    ∃ back : Slice U8 → Slice U8, core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut
      { start := n } out = ok (out.drop n, back) ∧
      ∀ s2 : Slice U8, (back s2).val = out.val.setSlice! n.val s2.val := by
  unfold core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut
  split_ifs with c
  · exact ⟨_, rfl, fun s2 => by simp⟩
  · exact absurd (by scalar_tac) c

theorem setSlice_drop {α : Type} (l s : List α) (n : Nat) (hs : s.length = l.length - n)
    (hn : n ≤ l.length) : (l.setSlice! n s).drop n = s := by
  unfold List.setSlice!
  have hk : min s.length (l.length - n) = s.length := by omega
  simp only [hk, List.append_assoc]
  rw [List.drop_left' (by simp; omega), List.take_of_length_le (le_refl _),
    List.drop_eq_nil_of_le (by omega), List.append_nil]

theorem slice_length_of {α : Type} (l : List α) (a b : Nat) (h : a ≤ b ∧ b ≤ l.length) :
    (l.slice a b).length = b - a := by
  rw [List.slice_length]; omega

theorem slice_slice {α : Type} (l : List α) (a b c d : Nat) (h : d ≤ b - a) :
    (l.slice a b).slice c d = l.slice (a + c) (a + d) := by
  simp only [List.slice, List.drop_take, List.take_take, List.drop_drop]
  congr 1
  omega

end Facts

/-! ## A chain -/

section Chain

-- One `simp` set closes the several goals of each case; not every lemma is
-- used in each.
set_option linter.unusedSimpArgs false

variable {L U Bl Ab Ab' Rq Rq' Rd Rf Ur Ur' : Type}

/-- What of the items an upper layer handed down reaches its lower layer's
above side: all of them in a chain whose lower layer takes refusals of what
it handed up (`id`), only the units when it drops them (`units`). -/
structure Pass {R F : Type} (pass : List (Item R F) → List (Item R F)) : Prop where
  nil : pass [] = []
  append : ∀ a b, pass (a ++ b) = pass a ++ pass b
  unit : ∀ r o, pass [.unit r o] = [.unit r o]

/-- The units of a list of items, refusals left out. -/
def units {R F : Type} (xs : List (Item R F)) : List (Item R F) :=
  xs.filter fun | .unit .. => true | .refusal _ => false

theorem pass_id {R F : Type} : Pass (id : List (Item R F) → List (Item R F)) :=
  ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem pass_units {R F : Type} : Pass (units : List (Item R F) → List (Item R F)) :=
  ⟨rfl, fun a b => by unfold units; exact List.filter_append a b, fun _ _ => rfl⟩

@[simp] theorem units_refusal {R F : Type} (w : F) : units [(.refusal w : Item R F)] = [] := rfl

@[simp] theorem aboves_map_above {Rq Ur : Type} (xs : List (Item Rq Ur)) :
    aboves (xs.map (Ev.above : Item Rq Ur → Ev Bl Ab Rq Ur Rd Rf)) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

@[simp] theorem belows_map_above {Rq Ur : Type} (xs : List (Item Rq Ur)) :
    belows (xs.map (Ev.above : Item Rq Ur → Ev Bl Ab Rq Ur Rd Rf)) = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

@[simp] theorem ups_map_above {Rq Ur : Type} (xs : List (Item Rq Ur)) :
    ups (xs.map (Ev.above : Item Rq Ur → Ev Bl Ab Rq Ur Rd Rf)) = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

@[simp] theorem downs_map_above {Rq Ur : Type} (xs : List (Item Rq Ur)) :
    downs (xs.map (Ev.above : Item Rq Ur → Ev Bl Ab Rq Ur Rd Rf)) = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

/-- Two parts joined by calls, by `pass`: what the lower layer handed up is
what the upper layer took from below, and what the lower layer took from
above is `pass` of what the upper layer handed down. -/
structure LinkedBy (pass : List (Item Rq Ur) → List (Item Rq Ur)) (h₁ : List (Ev Bl Ab Rq Ur Rd Rf))
    (h₂ : List (Ev Ab Ab' Rq' Ur' Rq Ur)) : Prop where
  up : ups h₁ = belows h₂
  down : aboves h₁ = pass (downs h₂)

/-- Two parts joined by calls: what the lower layer handed up is what the
upper layer took from below, and what the lower layer took from above is
what the upper layer handed down. -/
abbrev Linked (h₁ : List (Ev Bl Ab Rq Ur Rd Rf)) (h₂ : List (Ev Ab Ab' Rq' Ur' Rq Ur)) : Prop :=
  LinkedBy id h₁ h₂

/-- A chain's state, its parts linked by `pass`: each part keeps its own
invariant, the two are linked, and what crossed the chain's sides is what
crossed the lower layer's below and down sides and the upper layer's up
and above sides. -/
abbrev ChainInvBy (pass : List (Item Rq Ur) → List (Item Rq Ur))
    (I₁ : L → List (Ev Bl Ab Rq Ur Rd Rf) → Prop)
    (I₂ : U → List (Ev Ab Ab' Rq' Ur' Rq Ur) → Prop) (s : layer.Chain L U Rq)
    (H : List (Ev Bl Ab' Rq' Ur' Rd Rf)) : Prop :=
  ∃ h₁ h₂, I₁ s.lower h₁ ∧ I₂ s.upper h₂ ∧ LinkedBy pass h₁ h₂ ∧
    belows H = belows h₁ ∧ downs H = downs h₁ ∧ ups H = ups h₂ ∧ aboves H = aboves h₂

/-- A chain's state: its parts linked. -/
abbrev ChainInv (I₁ : L → List (Ev Bl Ab Rq Ur Rd Rf) → Prop)
    (I₂ : U → List (Ev Ab Ab' Rq' Ur' Rq Ur) → Prop) (s : layer.Chain L U Rq)
    (H : List (Ev Bl Ab' Rq' Ur' Rd Rf)) : Prop :=
  ChainInvBy id I₁ I₂ s H

/-- Right after an arrival `lo` handed up, a refusal of it from above, with
the same arguments, returns, and `pass` of it is taken from above. -/
def RefusesBy (lo : layer.Layer L Bl Ab Rq Rd Rf Ur) (I₁ : L → List (Ev Bl Ab Rq Ur Rd Rf) → Prop)
    (pass : List (Item Rq Ur) → List (Item Rq Ur)) : Prop :=
  ∀ {s h s'} (now : U64) (b : Bl) (o : Slice U8) (rg : layer.Range Ab) (why : Ur),
    I₁ s h → lo.arrive s now b o = ok (.Up rg, s') → ∃ s'', lo.refused s' now b o why = ok s'' ∧
      I₁ s'' (h ++ [.below b o.val, .up rg.said (o.val.slice rg.start.val rg.end.val)] ++
        (pass [.refusal why]).map Ev.above)

theorem Answers.refusesBy {lo : layer.Layer L Bl Ab Rq Rd Rf Ur}
    {I₁ : L → List (Ev Bl Ab Rq Ur Rd Rf) → Prop} (ha : Answers lo I₁) : RefusesBy lo I₁ id := by
  intro s h s' now b o rg why i e
  obtain ⟨s'', er, j⟩ := ha.refused now b o rg why i e
  exact ⟨s'', er, by simpa using j⟩

variable {lo : layer.Layer L Bl Ab Rq Rd Rf Ur} {up : layer.Layer U Ab Ab' Rq' Rq Ur Ur'}
  {b₁ b₂ : Nat} {I₁ : L → List (Ev Bl Ab Rq Ur Rd Rf) → Prop}
  {I₂ : U → List (Ev Ab Ab' Rq' Ur' Rq Ur) → Prop} {pass : List (Item Rq Ur) → List (Item Rq Ur)}

theorem chain_arrive (pp : Pass pass) (hl : Lawful lo b₁ I₁) (hr : RefusesBy lo I₁ pass)
    (hu : Lawful up b₂ I₂)
    {s : layer.Chain L U Rq} {H : List (Ev Bl Ab' Rq' Ur' Rd Rf)} (now : U64) (b : Bl)
    (o : Slice U8) (inv : ChainInvBy pass I₁ I₂ s H) :
    ∃ a s', (layer.Chain.Insts.Fictionet_coreLayerLayer up lo).arrive s now b o = ok (a, s') ∧
      Fits o.val a ∧ ChainInvBy pass I₁ I₂ s' (H ++ .below b o.val :: answer o.val a) := by
  obtain ⟨h₁, h₂, i₁, i₂, lk, eb, ed, eu, ea⟩ := inv
  obtain ⟨a₁, s₁, e₁, f₁, j₁⟩ := hl.arrive now b o i₁
  cases a₁ with
  | Done =>
    refine ⟨.Done, { s with lower := s₁, upper := s.upper }, ?_, trivial, _, h₂, j₁, i₂,
      ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · simp [layer.Chain.Insts.Fictionet_coreLayerLayer.arrive, layer.arrive_through, e₁]
    all_goals simp [answer, lk.up, lk.down, pp.append, pp.unit, pp.nil, eb, ed, eu, ea]
  | Refused f =>
    refine ⟨.Refused f, { s with lower := s₁, upper := s.upper }, ?_, trivial, _, h₂, j₁, i₂,
      ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · simp [layer.Chain.Insts.Fictionet_coreLayerLayer.arrive, layer.arrive_through, e₁]
    all_goals simp [answer, lk.up, lk.down, pp.append, pp.unit, pp.nil, eb, ed, eu, ea]
  | Up rg =>
    obtain ⟨sub, ei, hsub⟩ := index_range o rg.start rg.end f₁
    have hsl : sub.val.length = rg.end.val - rg.start.val := by
      rw [hsub]; exact slice_length_of _ _ _ f₁
    obtain ⟨a₂, s₂, e₂, f₂, j₂⟩ := hu.arrive now rg.said sub i₂
    cases a₂ with
    | Done =>
      refine ⟨.Done, { s with lower := s₁, upper := s₂ }, ?_, trivial, _, _, j₁, j₂,
        ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
      · simp [layer.Chain.Insts.Fictionet_coreLayerLayer.arrive, layer.arrive_through, e₁, ei, e₂]
      all_goals simp [answer, lk.up, lk.down, pp.append, pp.unit, pp.nil, eb, ed, eu, ea, hsub]
    | Refused why =>
      obtain ⟨s₃, e₃, j₃⟩ := hr now b o rg why i₁ e₁
      refine ⟨.Done, { s with lower := s₃, upper := s₂ }, ?_, trivial, _, _, j₃, j₂,
        ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
      · simp [layer.Chain.Insts.Fictionet_coreLayerLayer.arrive, layer.arrive_through, e₁, ei, e₂,
          e₃]
      all_goals simp [answer, lk.up, lk.down, pp.append, pp.unit, pp.nil, eb, ed, eu, ea, hsub]
    | Up inner =>
      have hmax := o.property
      obtain ⟨i, ei1, hi⟩ := usize_add (x := rg.start) (y := inner.start) (by simp [Fits] at f₁ f₂; omega)
      obtain ⟨i1, ei2, hi1⟩ := usize_add (x := rg.start) (y := inner.end) (by simp [Fits] at f₁ f₂; omega)
      refine ⟨.Up { inner with start := i, «end» := i1 }, { s with lower := s₁, upper := s₂ }, ?_,
        ?_, _, _, j₁, j₂, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
      · simp [layer.Chain.Insts.Fictionet_coreLayerLayer.arrive, layer.arrive_through, e₁, ei, e₂,
          ei1, ei2]
      · simp only [Fits] at f₁ f₂ ⊢
        omega
      all_goals simp only [Fits] at f₁ f₂
      all_goals simp [answer, lk.up, lk.down, pp.append, pp.unit, pp.nil, eb, ed, eu, ea, hsub, hi, hi1,
        slice_slice _ _ _ _ _ (show inner.end.val ≤ rg.end.val - rg.start.val by omega)]

theorem chain_header (pp : Pass pass) (hl : Lawful lo b₁ I₁) (hu : Lawful up b₂ I₂) (hb : b₁ + b₂ ≤ Usize.max)
    {s : layer.Chain L U Rq} {H : List (Ev Bl Ab' Rq' Ur' Rd Rf)} (rq : Rq')
    (inv : ChainInvBy pass I₁ I₂ s H) :
    ∃ o, (layer.Chain.Insts.Fictionet_coreLayerLayer up lo).header s rq = ok o ∧
      ∀ hd, o = some hd → hd.len.val ≤ b₁ + b₂ ∧
        ∀ (now : U64) (out : Slice U8), hd.len.val ≤ out.length →
          ∃ s' out', (layer.Chain.Insts.Fictionet_coreLayerLayer up lo).wrap s now rq out =
              ok (s', out') ∧ out'.length = out.length ∧
            out'.val.drop hd.len.val = out.val.drop hd.len.val ∧
            ChainInvBy pass I₁ I₂ s' (H ++ [.above (.unit rq (out.val.drop hd.len.val)),
              .down (.unit hd.requested out'.val)]) := by
  obtain ⟨h₁, h₂, i₁, i₂, lk, eb, ed, eu, ea⟩ := inv
  obtain ⟨o₂, eh₂, k₂⟩ := hu.header rq i₂
  cases o₂ with
  | none =>
    refine ⟨none, ?_, fun hd h => by cases h⟩
    simp [layer.Chain.Insts.Fictionet_coreLayerLayer.header, layer.header_through, eh₂]
  | some inner =>
    obtain ⟨bi, k₂⟩ := k₂ inner rfl
    obtain ⟨o₁, eh₁, k₁⟩ := hl.header inner.requested i₁
    cases o₁ with
    | none =>
      refine ⟨none, ?_, fun hd h => by cases h⟩
      simp [layer.Chain.Insts.Fictionet_coreLayerLayer.header, layer.header_through, eh₂, eh₁]
    | some outer =>
      obtain ⟨bo, k₁⟩ := k₁ outer rfl
      obtain ⟨len, el, hlen⟩ := usize_add (x := outer.len) (y := inner.len) (by omega)
      refine ⟨some { outer with len := len }, ?_, ?_⟩
      · simp [layer.Chain.Insts.Fictionet_coreLayerLayer.header, layer.header_through, eh₂, eh₁, el]
      rintro hd ⟨⟩
      refine ⟨by simp only; omega, fun now out hout => ?_⟩
      simp only [Slice.length] at hout
      have hol : outer.len.val ≤ out.length := by simp only [Slice.length]; omega
      obtain ⟨back, eix, hback⟩ := index_from out outer.len hol
      obtain ⟨s₂, s1, ew₂, l2, d2, j₂⟩ := k₂ now (out.drop outer.len)
        (by simp only [Slice.length, Slice.getElem!_val_drop, List.length_drop]; omega)
      have hl1 : (back s1).length = out.length := by
        simp only [Slice.length, hback, List.length_setSlice!]
      obtain ⟨s₁, out2, ew₁, l1, d1, j₁⟩ := k₁ now (back s1) (by rw [hl1]; exact hol)
      have hs1 : s1.val.length = out.val.length - outer.len.val := by
        have := l2; simp only [Slice.length, Slice.getElem!_val_drop, List.length_drop] at this
        exact this
      have hd1 : (back s1).val.drop outer.len.val = s1.val := by
        rw [hback]; exact setSlice_drop _ _ _ hs1 hol
      have hunit : out.val.drop (outer.len.val + inner.len.val) = s1.val.drop inner.len.val := by
        rw [d2]; simp [List.drop_drop]
      refine ⟨{ s with lower := s₁, upper := s₂ }, out2, ?_, ?_, ?_, _, _, j₁, j₂, ⟨?_, ?_⟩,
        ?_, ?_, ?_, ?_⟩
      · simp [layer.Chain.Insts.Fictionet_coreLayerLayer.wrap, layer.wrap_through, eh₂, eh₁, eix,
          ew₂, ew₁]
      · rw [l1, hl1]
      · simp only [hlen]
        rw [← List.drop_drop, d1, hd1, ← hunit]
      all_goals simp [lk.up, lk.down, pp.append, pp.unit, pp.nil, eb, ed, eu, ea, hd1, hlen, hunit]

theorem chain_want (hl : Lawful lo b₁ I₁) (hu : Lawful up b₂ I₂) {s : layer.Chain L U Rq}
    {H : List (Ev Bl Ab' Rq' Ur' Rd Rf)} (now : U64) (rq : Rq') (inv : ChainInvBy pass I₁ I₂ s H) :
    ∃ s', (layer.Chain.Insts.Fictionet_coreLayerLayer up lo).want s now rq = ok s' ∧
      ChainInvBy pass I₁ I₂ s' H := by
  obtain ⟨h₁, h₂, i₁, i₂, lk, eb, ed, eu, ea⟩ := inv
  obtain ⟨o₂, eh₂, -⟩ := hu.header rq i₂
  cases o₂ with
  | none =>
    obtain ⟨s₂, ew, j₂⟩ := hu.want now rq i₂
    exact ⟨{ s with upper := s₂ }, by
      simp [layer.Chain.Insts.Fictionet_coreLayerLayer.want, eh₂, ew], h₁, h₂, i₁, j₂, lk, eb, ed,
      eu, ea⟩
  | some inner =>
    obtain ⟨s₁, ew, j₁⟩ := hl.want now inner.requested i₁
    exact ⟨{ s with lower := s₁ }, by
      simp [layer.Chain.Insts.Fictionet_coreLayerLayer.want, eh₂, ew], h₁, h₂, j₁, i₂, lk, eb, ed,
      eu, ea⟩

theorem chain_wake (hl : Lawful lo b₁ I₁) (hu : Lawful up b₂ I₂) {s : layer.Chain L U Rq}
    {H : List (Ev Bl Ab' Rq' Ur' Rd Rf)} (inv : ChainInvBy pass I₁ I₂ s H) :
    ∃ w, (layer.Chain.Insts.Fictionet_coreLayerLayer up lo).wake s = ok w := by
  obtain ⟨h₁, h₂, i₁, i₂, -⟩ := inv
  obtain ⟨w₁, e₁⟩ := hl.wake i₁
  obtain ⟨w₂, e₂⟩ := hu.wake i₂
  by_cases c : w₁.val < w₂.val
  · exact ⟨w₁, by simp [layer.Chain.Insts.Fictionet_coreLayerLayer.wake, e₁, e₂, c]⟩
  · exact ⟨w₂, by simp [layer.Chain.Insts.Fictionet_coreLayerLayer.wake, e₁, e₂, c]⟩

theorem chain_prepare (pp : Pass pass) (hl : Lawful lo b₁ I₁) (hu : Lawful up b₂ I₂) (hb : b₁ + b₂ ≤ Usize.max)
    {s : layer.Chain L U Rq} {H : List (Ev Bl Ab' Rq' Ur' Rd Rf)} (now : U64)
    (inv : ChainInvBy pass I₁ I₂ s H) :
    ∃ o s', (layer.Chain.Insts.Fictionet_coreLayerLayer up lo).prepare s now = ok (o, s') ∧
      ChainInvBy pass I₁ I₂ s' H ∧
      ∀ hd, o = some hd → hd.len.val ≤ b₁ + b₂ ∧ ∀ out : Slice U8, out.length = hd.len.val →
        ∃ s'' out', (layer.Chain.Insts.Fictionet_coreLayerLayer up lo).emit s' now out =
            ok (s'', out') ∧ out'.length = hd.len.val ∧
          ChainInvBy pass I₁ I₂ s'' (H ++ [.down (.unit hd.requested out'.val)]) := by
  obtain ⟨h₁, h₂, i₁, i₂, lk, eb, ed, eu, ea⟩ := inv
  obtain ⟨o₁, s₁, ep₁, j₁, k₁⟩ := hl.prepare now i₁
  cases o₁ with
  | some hd₁ =>
    refine ⟨some hd₁, { lower := s₁, upper := s.upper, pending := .Lower }, ?_,
      ⟨h₁, h₂, j₁, i₂, lk, eb, ed, eu, ea⟩, ?_⟩
    · simp [layer.Chain.Insts.Fictionet_coreLayerLayer.prepare, layer.prepare_through, ep₁]
    · rintro hd ⟨⟩
      obtain ⟨bd, k₁⟩ := k₁ hd₁ rfl
      refine ⟨by omega, fun out hl' => ?_⟩
      obtain ⟨s₁', out', ee, l', j₁'⟩ := k₁ out hl'
      refine ⟨{ lower := s₁', upper := s.upper, pending := .Nothing }, out', ?_, l', _, h₂, j₁', i₂,
        ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
      · simp [layer.Chain.Insts.Fictionet_coreLayerLayer.emit, layer.emit_through, ee]
      all_goals simp [lk.up, lk.down, pp.append, pp.unit, pp.nil, eb, ed, eu, ea]
  | none =>
    obtain ⟨o₂, s₂, ep₂, j₂, k₂⟩ := hu.prepare now i₂
    cases o₂ with
    | none =>
      refine ⟨none, { lower := s₁, upper := s₂, pending := .Nothing }, ?_,
        ⟨h₁, h₂, j₁, j₂, lk, eb, ed, eu, ea⟩, fun hd h => by cases h⟩
      simp [layer.Chain.Insts.Fictionet_coreLayerLayer.prepare, layer.prepare_through, ep₁, ep₂]
    | some unit =>
      obtain ⟨bu, k₂⟩ := k₂ unit rfl
      obtain ⟨o₃, eh, kh⟩ := hl.header unit.requested j₁
      cases o₃ with
      | none =>
        obtain ⟨s₃, ew, j₃⟩ := hl.want now unit.requested j₁
        obtain ⟨o₄, s₄, ep₄, j₄, k₄⟩ := hl.prepare now j₃
        cases o₄ with
        | none =>
          refine ⟨none, { lower := s₄, upper := s₂, pending := .Nothing }, ?_,
            ⟨h₁, h₂, j₄, j₂, lk, eb, ed, eu, ea⟩, fun hd h => by cases h⟩
          simp [layer.Chain.Insts.Fictionet_coreLayerLayer.prepare, layer.prepare_through,
            layer.prepare_lower, ep₁, ep₂, eh, ew, ep₄]
        | some hd₄ =>
          refine ⟨some hd₄, { lower := s₄, upper := s₂, pending := .Lower }, ?_,
            ⟨h₁, h₂, j₄, j₂, lk, eb, ed, eu, ea⟩, ?_⟩
          · simp [layer.Chain.Insts.Fictionet_coreLayerLayer.prepare, layer.prepare_through,
              layer.prepare_lower, ep₁, ep₂, eh, ew, ep₄]
          · rintro hd ⟨⟩
            obtain ⟨bd, k₄⟩ := k₄ hd₄ rfl
            refine ⟨by omega, fun out hl' => ?_⟩
            obtain ⟨s₄', out', ee, l', j₄'⟩ := k₄ out hl'
            refine ⟨{ lower := s₄', upper := s₂, pending := .Nothing }, out', ?_, l', _, h₂, j₄', j₂,
              ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
            · simp [layer.Chain.Insts.Fictionet_coreLayerLayer.emit, layer.emit_through, ee]
            all_goals simp [lk.up, lk.down, pp.append, pp.unit, pp.nil, eb, ed, eu, ea]
      | some outer =>
        obtain ⟨bo, kw⟩ := kh outer rfl
        obtain ⟨len, el, hlen⟩ := usize_add (x := outer.len) (y := unit.len) (by omega)
        refine ⟨some { outer with len := len },
          { lower := s₁, upper := s₂, pending := .Upper outer.len unit.requested }, ?_,
          ⟨h₁, h₂, j₁, j₂, lk, eb, ed, eu, ea⟩, ?_⟩
        · simp [layer.Chain.Insts.Fictionet_coreLayerLayer.prepare, layer.prepare_through, ep₁,
            ep₂, eh, el]
        rintro hd ⟨⟩
        refine ⟨by simp only; omega, fun out hout => ?_⟩
        simp only [Slice.length] at hout
        have hol : outer.len.val ≤ out.length := by simp only [Slice.length]; omega
        obtain ⟨back, eix, hback⟩ := index_from out outer.len hol
        obtain ⟨s₂', s1, ee₂, l2, j₂'⟩ := k₂ (out.drop outer.len)
          (by simp only [Slice.length, Slice.getElem!_val_drop, List.length_drop]; omega)
        have hl1 : (back s1).length = out.length := by
          simp only [Slice.length, hback, List.length_setSlice!]
        obtain ⟨s₁', out2, ew₁, l1, d1, j₁'⟩ := kw now (back s1) (by rw [hl1]; exact hol)
        have hs1 : s1.val.length = out.val.length - outer.len.val := by
          simp only [Slice.length] at l2; omega
        have hd1 : (back s1).val.drop outer.len.val = s1.val := by
          rw [hback]; exact setSlice_drop _ _ _ hs1 hol
        refine ⟨{ lower := s₁', upper := s₂', pending := .Nothing }, out2, ?_, ?_, _, _, j₁', j₂',
          ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
        · simp [layer.Chain.Insts.Fictionet_coreLayerLayer.emit, layer.emit_through, eix, ee₂, ew₁]
        · rw [l1, hl1]; simp only [Slice.length]; exact hout
        all_goals simp [lk.up, lk.down, pp.append, pp.unit, pp.nil, eb, ed, eu, ea, hd1]

/-- A chain is lawful, its parts linked by `pass`, when its lower layer is
lawful and takes `pass` of a refusal of what it hands up, its upper layer
is lawful, and their lengths add up inside a `usize`. -/
theorem chain_lawful_by (pp : Pass pass) (hl : Lawful lo b₁ I₁) (hr : RefusesBy lo I₁ pass)
    (hu : Lawful up b₂ I₂) (hb : b₁ + b₂ ≤ Usize.max) :
    Lawful (layer.Chain.Insts.Fictionet_coreLayerLayer up lo) (b₁ + b₂) (ChainInvBy pass I₁ I₂) where
  arrive now b o inv := chain_arrive pp hl hr hu now b o inv
  header rq inv := chain_header pp hl hu hb rq inv
  want now rq inv := chain_want hl hu now rq inv
  prepare now inv := chain_prepare pp hl hu hb now inv
  wake inv := chain_wake hl hu inv

/-- A chain is lawful, its parts linked, when its lower layer is lawful and
takes refusals of what it hands up, its upper layer is lawful, and their
lengths add up inside a `usize`. -/
theorem chain_lawful (hl : Lawful lo b₁ I₁) (ha : Answers lo I₁) (hu : Lawful up b₂ I₂)
    (hb : b₁ + b₂ ≤ Usize.max) :
    Lawful (layer.Chain.Insts.Fictionet_coreLayerLayer up lo) (b₁ + b₂) (ChainInv I₁ I₂) :=
  chain_lawful_by pass_id hl ha.refusesBy hu hb

/-- A chain answers a refusal from above it by leaving its state as it is
(`Chain::refused`): its upper layer, which handed up what was refused,
never takes the refusal. -/
theorem chain_refused_keeps (s : layer.Chain L U Rq) (now : U64) (b : Bl) (o : Slice U8)
    (why : Ur') : (layer.Chain.Insts.Fictionet_coreLayerLayer up lo).refused s now b o why = ok s :=
  rfl

/-- A lawful chain, as the lower layer of another chain, passes only the
units of what the layer above it hands down: a refusal from above leaves it
as the arrival left it. -/
theorem chain_refuses_units {L₀ Ab₀ Rq₀ Ur₀ : Type} {lo₀ : layer.Layer L₀ Bl Ab₀ Rq₀ Rd Rf Ur₀}
    {up₀ : layer.Layer U Ab₀ Ab Rq Rq₀ Ur₀ Ur} {bound : Nat}
    {Inv : layer.Chain L₀ U Rq₀ → List (Ev Bl Ab Rq Ur Rd Rf) → Prop}
    (hc : Lawful (layer.Chain.Insts.Fictionet_coreLayerLayer up₀ lo₀) bound Inv) :
    RefusesBy (layer.Chain.Insts.Fictionet_coreLayerLayer up₀ lo₀) Inv units := by
  intro s h s' now b o rg why i ea
  refine ⟨s', rfl, ?_⟩
  obtain ⟨a, s₁, e, -, j⟩ := hc.arrive now b o i
  rw [ea] at e
  simp only [ok.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  simpa [answer] using j

end Chain

/-! ## A pair -/

section Pair

variable {Bl Ab Rq Rq' Ur Ur' Rd Rf Rf' : Type}

/-- An item of one layer of a pair, as the pair's: a request or refusal
from above is tagged with the layer, a refusal down is the layer's. -/
def Item.lift {R R' F F' : Type} (f : R → R') (g : F → F') : Item R F → Item R' F'
  | .unit r o => .unit (f r) o
  | .refusal w => .refusal (g w)

/-- What crossed one layer of a pair, as what crossed the pair. -/
def Ev.lift (fa : Rq → Rq') (fu : Ur → Ur') (fd : Rf → Rf') :
    Ev Bl Ab Rq Ur Rd Rf → Ev Bl Ab Rq' Ur' Rd Rf'
  | .below b o => .below b o
  | .up a o => .up a o
  | .above w => .above (w.lift fa fu)
  | .down d => .down (d.lift id fd)

@[simp] theorem belows_lift (fa : Rq → Rq') (fu : Ur → Ur') (fd : Rf → Rf')
    (es : List (Ev Bl Ab Rq Ur Rd Rf)) : belows (es.map (Ev.lift fa fu fd)) = belows es := by
  induction es with
  | nil => rfl
  | cons e es ih => cases e <;> simp [Ev.lift, ih]

@[simp] theorem ups_lift (fa : Rq → Rq') (fu : Ur → Ur') (fd : Rf → Rf')
    (es : List (Ev Bl Ab Rq Ur Rd Rf)) : ups (es.map (Ev.lift fa fu fd)) = ups es := by
  induction es with
  | nil => rfl
  | cons e es ih => cases e <;> simp [Ev.lift, ih]

end Pair

section Pair2

variable {A B Bl Ab Rq₁ Rq₂ Ur₁ Ur₂ Rd Rf : Type}

/-- What crossed a pair's sides `H` is what crossed its first layer's `h₁`
and its second layer's `h₂`, each in its own order: each call of the pair
passed one layer's items, tagged; an item from below went to the first
layer when its number (`num`) is `n₁`, else to the second when it is `n₂`,
else it was refused with `Neither`. -/
inductive Merge (num : layer.Number Bl) (n₁ n₂ : U32) :
    List (Ev Bl Ab (layer.Either Rq₁ Rq₂) (layer.Either Ur₁ Ur₂) Rd (layer.PairRefusal Rf)) →
    List (Ev Bl Ab Rq₁ Ur₁ Rd Rf) → List (Ev Bl Ab Rq₂ Ur₂ Rd Rf) → Prop
  | nil : Merge num n₁ n₂ [] [] []
  | first {H h₁ h₂} (es : List (Ev Bl Ab Rq₁ Ur₁ Rd Rf)) : Merge num n₁ n₂ H h₁ h₂ →
      (∀ b o, Ev.below b o ∈ es → num.number b = ok n₁) →
      Merge num n₁ n₂ (H ++ es.map (Ev.lift .First .First .Refused)) (h₁ ++ es) h₂
  | second {H h₁ h₂} (es : List (Ev Bl Ab Rq₂ Ur₂ Rd Rf)) : Merge num n₁ n₂ H h₁ h₂ →
      (∀ b o, Ev.below b o ∈ es → num.number b = ok n₂ ∧ n₂ ≠ n₁) →
      Merge num n₁ n₂ (H ++ es.map (Ev.lift .Second .Second .Refused)) h₁ (h₂ ++ es)
  | neither {H h₁ h₂} (b : Bl) (o : List U8) (n : U32) : Merge num n₁ n₂ H h₁ h₂ →
      num.number b = ok n → n ≠ n₁ → n ≠ n₂ →
      Merge num n₁ n₂ (H ++ [.below b o, .down (.refusal .Neither)]) h₁ h₂

/-- A pair's state: each layer keeps its own invariant, and what crossed the
pair is a merge of what crossed each, by the pair's numbers. -/
abbrev PairInv (num : layer.Number Bl) (I₁ : A → List (Ev Bl Ab Rq₁ Ur₁ Rd Rf) → Prop)
    (I₂ : B → List (Ev Bl Ab Rq₂ Ur₂ Rd Rf) → Prop) (s : layer.Pair A B)
    (H : List (Ev Bl Ab (layer.Either Rq₁ Rq₂) (layer.Either Ur₁ Ur₂) Rd (layer.PairRefusal Rf))) :
    Prop :=
  ∃ h₁ h₂, I₁ s.first h₁ ∧ I₂ s.second h₂ ∧ Merge num s.first_number s.second_number H h₁ h₂

open Classical in
/-- The first layer of a pair took from below exactly the items of the
pair whose number is the first's, in order. -/
theorem Merge.belows_first {num : layer.Number Bl} {n₁ n₂ : U32} {H h₁ h₂}
    (m : Merge (Rq₁ := Rq₁) (Rq₂ := Rq₂) (Ur₁ := Ur₁) (Ur₂ := Ur₂) (Ab := Ab) (Rd := Rd)
      (Rf := Rf) num n₁ n₂ H h₁ h₂) :
    belows h₁ = (belows H).filter (fun x => decide (num.number x.1 = ok n₁)) := by
  induction m with
  | nil => rfl
  | first es _ hn ih =>
    rw [belows_append, belows_append, belows_lift, List.filter_append, ← ih]
    congr 1
    refine (List.filter_eq_self.mpr fun x hx => ?_).symm
    obtain ⟨e, he, ex⟩ := List.mem_filterMap.mp hx
    cases e <;> simp only [Ev.asBelow, reduceCtorEq, Option.some.injEq] at ex
    subst ex
    simpa using hn _ _ he
  | second es _ hn ih =>
    rw [belows_append, belows_lift, List.filter_append, ← ih]
    refine (List.append_right_eq_self.mpr (List.filter_eq_nil_iff.mpr fun x hx => ?_)).symm
    obtain ⟨e, he, ex⟩ := List.mem_filterMap.mp hx
    cases e <;> simp only [Ev.asBelow, reduceCtorEq, Option.some.injEq] at ex
    subst ex
    obtain ⟨e₂, ne⟩ := hn _ _ he
    simp only [e₂, ok.injEq, decide_eq_true_eq]
    exact fun h => ne h
  | neither b o n _ hn n1 n2 ih =>
    rw [belows_append, List.filter_append, ← ih]
    simp [hn, n1]

open Classical in
/-- The second layer of a pair took from below exactly the items of the
pair whose number is the second's and not the first's, in order. -/
theorem Merge.belows_second {num : layer.Number Bl} {n₁ n₂ : U32} {H h₁ h₂}
    (m : Merge (Rq₁ := Rq₁) (Rq₂ := Rq₂) (Ur₁ := Ur₁) (Ur₂ := Ur₂) (Ab := Ab) (Rd := Rd)
      (Rf := Rf) num n₁ n₂ H h₁ h₂) :
    belows h₂ = (belows H).filter (fun x => decide (num.number x.1 = ok n₂ ∧ n₂ ≠ n₁)) := by
  induction m with
  | nil => rfl
  | first es _ hn ih =>
    rw [belows_append, belows_lift, List.filter_append, ← ih]
    refine (List.append_right_eq_self.mpr (List.filter_eq_nil_iff.mpr fun x hx => ?_)).symm
    obtain ⟨e, he, ex⟩ := List.mem_filterMap.mp hx
    cases e <;> simp only [Ev.asBelow, reduceCtorEq, Option.some.injEq] at ex
    subst ex
    have e₁ := hn _ _ he
    simp only [e₁, ok.injEq, decide_eq_true_eq, not_and, not_not]
    exact fun h => h.symm
  | second es _ hn ih =>
    rw [belows_append, belows_append, belows_lift, List.filter_append, ← ih]
    congr 1
    refine (List.filter_eq_self.mpr fun x hx => ?_).symm
    obtain ⟨e, he, ex⟩ := List.mem_filterMap.mp hx
    cases e <;> simp only [Ev.asBelow, reduceCtorEq, Option.some.injEq] at ex
    subst ex
    simpa using hn _ _ he
  | neither b o n _ hn n1 n2 ih =>
    rw [belows_append, List.filter_append, ← ih]
    simp [hn, n2]

/-- The translated `Pair` of two layers, side by side over `num`. -/
abbrev pair (la : layer.Layer A Bl Ab Rq₁ Rd Rf Ur₁) (lb : layer.Layer B Bl Ab Rq₂ Rd Rf Ur₂)
    (num : layer.Number Bl) :
    layer.Layer (layer.Pair A B) Bl Ab (layer.Either Rq₁ Rq₂) Rd (layer.PairRefusal Rf)
      (layer.Either Ur₁ Ur₂) :=
  layer.Pair.Insts.Fictionet_coreLayerLayerClause0_BelowClause0_AboveEitherClause0_RequestedPairRefusalEither
    la lb num

variable {la : layer.Layer A Bl Ab Rq₁ Rd Rf Ur₁} {lb : layer.Layer B Bl Ab Rq₂ Rd Rf Ur₂}
  {num : layer.Number Bl} {bA bB : Nat} {IA : A → List (Ev Bl Ab Rq₁ Ur₁ Rd Rf) → Prop}
  {IB : B → List (Ev Bl Ab Rq₂ Ur₂ Rd Rf) → Prop}

theorem below_of_arrival {Rq Ur : Type} {b b' : Bl} {o o' : List U8} {a : layer.Arrival Ab Rf}
    (h : (Ev.below b' o' : Ev Bl Ab Rq Ur Rd Rf) ∈ Ev.below b o :: answer o a) : b' = b := by
  cases a <;> simp [answer] at h <;> exact h.1

theorem pair_arrive (hA : Lawful la bA IA) (hB : Lawful lb bB IB)
    (total : ∀ x, ∃ n, num.number x = ok n) {s : layer.Pair A B}
    {H : List (Ev Bl Ab (layer.Either Rq₁ Rq₂) (layer.Either Ur₁ Ur₂) Rd (layer.PairRefusal Rf))}
    (now : U64) (b : Bl) (o : Slice U8) (inv : PairInv num IA IB s H) :
    ∃ a s', (pair la lb num).arrive s now b o = ok (a, s') ∧ Fits o.val a ∧
      PairInv num IA IB s' (H ++ .below b o.val :: answer o.val a) := by
  obtain ⟨h₁, h₂, i₁, i₂, mg⟩ := inv
  obtain ⟨n, en⟩ := total b
  by_cases c1 : n = s.first_number
  · obtain ⟨a₁, s₁, e₁, f₁, j₁⟩ := hA.arrive now b o i₁
    have mg' := Merge.first (.below b o.val :: answer o.val a₁) mg (fun b' o' hm => by
      rw [below_of_arrival hm, en, c1])
    cases a₁ with
    | Done =>
      refine ⟨.Done, { s with first := s₁ }, ?_, trivial, _, h₂, j₁, i₂, ?_⟩
      · simp [layer.Pair.Insts.Fictionet_coreLayerLayerClause0_BelowClause0_AboveEitherClause0_RequestedPairRefusalEither.arrive,
          en, c1, e₁]
      · simpa [answer, Ev.lift] using mg'
    | Up rg =>
      refine ⟨.Up rg, { s with first := s₁ }, ?_, f₁, _, h₂, j₁, i₂, ?_⟩
      · simp [layer.Pair.Insts.Fictionet_coreLayerLayerClause0_BelowClause0_AboveEitherClause0_RequestedPairRefusalEither.arrive,
          en, c1, e₁]
      · simpa [answer, Ev.lift] using mg'
    | Refused why =>
      refine ⟨.Refused (.Refused why), { s with first := s₁ }, ?_, trivial, _, h₂, j₁, i₂, ?_⟩
      · simp [layer.Pair.Insts.Fictionet_coreLayerLayerClause0_BelowClause0_AboveEitherClause0_RequestedPairRefusalEither.arrive,
          en, c1, e₁]
      · simpa [answer, Ev.lift, Item.lift] using mg'
  by_cases c2 : n = s.second_number
  · obtain ⟨a₂, s₂, e₂, f₂, j₂⟩ := hB.arrive now b o i₂
    have c1' : ¬ s.second_number = s.first_number := c2 ▸ c1
    have mg' := Merge.second (.below b o.val :: answer o.val a₂) mg (fun b' o' hm => by
      rw [below_of_arrival hm, en, c2]
      exact ⟨rfl, fun h => c1 (c2.trans h)⟩)
    cases a₂ with
    | Done =>
      refine ⟨.Done, { s with second := s₂ }, ?_, trivial, h₁, _, i₁, j₂, ?_⟩
      · simp [layer.Pair.Insts.Fictionet_coreLayerLayerClause0_BelowClause0_AboveEitherClause0_RequestedPairRefusalEither.arrive,
          en, c2, c1', e₂]
      · simpa [answer, Ev.lift] using mg'
    | Up rg =>
      refine ⟨.Up rg, { s with second := s₂ }, ?_, f₂, h₁, _, i₁, j₂, ?_⟩
      · simp [layer.Pair.Insts.Fictionet_coreLayerLayerClause0_BelowClause0_AboveEitherClause0_RequestedPairRefusalEither.arrive,
          en, c2, c1', e₂]
      · simpa [answer, Ev.lift] using mg'
    | Refused why =>
      refine ⟨.Refused (.Refused why), { s with second := s₂ }, ?_, trivial, h₁, _, i₁, j₂, ?_⟩
      · simp [layer.Pair.Insts.Fictionet_coreLayerLayerClause0_BelowClause0_AboveEitherClause0_RequestedPairRefusalEither.arrive,
          en, c2, c1', e₂]
      · simpa [answer, Ev.lift, Item.lift] using mg'
  · refine ⟨.Refused .Neither, s, ?_, trivial, h₁, h₂, i₁, i₂, ?_⟩
    · simp [layer.Pair.Insts.Fictionet_coreLayerLayerClause0_BelowClause0_AboveEitherClause0_RequestedPairRefusalEither.arrive,
        en, c1, c2]
    · simpa [answer] using Merge.neither b o.val n mg en c1 c2

theorem pair_header (hA : Lawful la bA IA) (hB : Lawful lb bB IB) {s : layer.Pair A B}
    {H : List (Ev Bl Ab (layer.Either Rq₁ Rq₂) (layer.Either Ur₁ Ur₂) Rd (layer.PairRefusal Rf))}
    (rq : layer.Either Rq₁ Rq₂) (inv : PairInv num IA IB s H) :
    ∃ o, (pair la lb num).header s rq = ok o ∧
      ∀ hd, o = some hd → hd.len.val ≤ max bA bB ∧
        ∀ (now : U64) (out : Slice U8), hd.len.val ≤ out.length →
          ∃ s' out', (pair la lb num).wrap s now rq out = ok (s', out') ∧
            out'.length = out.length ∧ out'.val.drop hd.len.val = out.val.drop hd.len.val ∧
            PairInv num IA IB s' (H ++ [.above (.unit rq (out.val.drop hd.len.val)),
              .down (.unit hd.requested out'.val)]) := by
  obtain ⟨h₁, h₂, i₁, i₂, mg⟩ := inv
  cases rq with
  | First r =>
    obtain ⟨o, e, k⟩ := hA.header r i₁
    refine ⟨o, by
      simp [layer.Pair.Insts.Fictionet_coreLayerLayerClause0_BelowClause0_AboveEitherClause0_RequestedPairRefusalEither.header, e],
      fun hd ho => ?_⟩
    obtain ⟨bd, k⟩ := k hd ho
    refine ⟨le_max_of_le_left bd, fun now out hl => ?_⟩
    obtain ⟨s', out', ew, l', d', j'⟩ := k now out hl
    refine ⟨{ s with first := s' }, out', by
      simp [layer.Pair.Insts.Fictionet_coreLayerLayerClause0_BelowClause0_AboveEitherClause0_RequestedPairRefusalEither.wrap, ew],
      l', d', _, h₂, j', i₂, ?_⟩
    simpa [Ev.lift, Item.lift] using
      Merge.first [.above (.unit r (out.val.drop hd.len.val)), .down (.unit hd.requested out'.val)]
        mg (by simp)
  | Second r =>
    obtain ⟨o, e, k⟩ := hB.header r i₂
    refine ⟨o, by
      simp [layer.Pair.Insts.Fictionet_coreLayerLayerClause0_BelowClause0_AboveEitherClause0_RequestedPairRefusalEither.header, e],
      fun hd ho => ?_⟩
    obtain ⟨bd, k⟩ := k hd ho
    refine ⟨le_max_of_le_right bd, fun now out hl => ?_⟩
    obtain ⟨s', out', ew, l', d', j'⟩ := k now out hl
    refine ⟨{ s with second := s' }, out', by
      simp [layer.Pair.Insts.Fictionet_coreLayerLayerClause0_BelowClause0_AboveEitherClause0_RequestedPairRefusalEither.wrap, ew],
      l', d', h₁, _, i₁, j', ?_⟩
    simpa [Ev.lift, Item.lift] using
      Merge.second [.above (.unit r (out.val.drop hd.len.val)), .down (.unit hd.requested out'.val)]
        mg (by simp)

theorem pair_want (hA : Lawful la bA IA) (hB : Lawful lb bB IB) {s : layer.Pair A B}
    {H : List (Ev Bl Ab (layer.Either Rq₁ Rq₂) (layer.Either Ur₁ Ur₂) Rd (layer.PairRefusal Rf))}
    (now : U64) (rq : layer.Either Rq₁ Rq₂) (inv : PairInv num IA IB s H) :
    ∃ s', (pair la lb num).want s now rq = ok s' ∧ PairInv num IA IB s' H := by
  obtain ⟨h₁, h₂, i₁, i₂, mg⟩ := inv
  cases rq with
  | First r =>
    obtain ⟨s', e, j⟩ := hA.want now r i₁
    exact ⟨{ s with first := s' }, by
      simp [layer.Pair.Insts.Fictionet_coreLayerLayerClause0_BelowClause0_AboveEitherClause0_RequestedPairRefusalEither.want, e],
      h₁, h₂, j, i₂, mg⟩
  | Second r =>
    obtain ⟨s', e, j⟩ := hB.want now r i₂
    exact ⟨{ s with second := s' }, by
      simp [layer.Pair.Insts.Fictionet_coreLayerLayerClause0_BelowClause0_AboveEitherClause0_RequestedPairRefusalEither.want, e],
      h₁, h₂, i₁, j, mg⟩

theorem pair_wake (hA : Lawful la bA IA) (hB : Lawful lb bB IB) {s : layer.Pair A B}
    {H : List (Ev Bl Ab (layer.Either Rq₁ Rq₂) (layer.Either Ur₁ Ur₂) Rd (layer.PairRefusal Rf))}
    (inv : PairInv num IA IB s H) : ∃ w, (pair la lb num).wake s = ok w := by
  obtain ⟨h₁, h₂, i₁, i₂, -⟩ := inv
  obtain ⟨w₁, e₁⟩ := hA.wake i₁
  obtain ⟨w₂, e₂⟩ := hB.wake i₂
  by_cases c : w₁.val < w₂.val
  · exact ⟨w₁, by
      simp [layer.Pair.Insts.Fictionet_coreLayerLayerClause0_BelowClause0_AboveEitherClause0_RequestedPairRefusalEither.wake,
        e₁, e₂, c]⟩
  · exact ⟨w₂, by
      simp [layer.Pair.Insts.Fictionet_coreLayerLayerClause0_BelowClause0_AboveEitherClause0_RequestedPairRefusalEither.wake,
        e₁, e₂, c]⟩

theorem pair_prepare (hA : Lawful la bA IA) (hB : Lawful lb bB IB) {s : layer.Pair A B}
    {H : List (Ev Bl Ab (layer.Either Rq₁ Rq₂) (layer.Either Ur₁ Ur₂) Rd (layer.PairRefusal Rf))}
    (now : U64) (inv : PairInv num IA IB s H) :
    ∃ o s', (pair la lb num).prepare s now = ok (o, s') ∧ PairInv num IA IB s' H ∧
      ∀ hd, o = some hd → hd.len.val ≤ max bA bB ∧ ∀ out : Slice U8, out.length = hd.len.val →
        ∃ s'' out', (pair la lb num).emit s' now out = ok (s'', out') ∧ out'.length = hd.len.val ∧
          PairInv num IA IB s'' (H ++ [.down (.unit hd.requested out'.val)]) := by
  obtain ⟨h₁, h₂, i₁, i₂, mg⟩ := inv
  -- An output of the first layer, written by its `emit`.
  have viaFirst : ∀ (t : A) (s₀ : layer.Pair A B) (hd : layer.Header Rd), s₀.first = t →
      s₀.second = s.second → s₀.first_number = s.first_number →
      s₀.second_number = s.second_number → s₀.turn = .First →
      (∀ out : Slice U8, out.length = hd.len.val → ∃ s'' out', la.emit t now out = ok (s'', out') ∧
        out'.length = hd.len.val ∧ IA s'' (h₁ ++ [.down (.unit hd.requested out'.val)])) →
      ∀ out : Slice U8, out.length = hd.len.val →
        ∃ s'' out', (pair la lb num).emit s₀ now out = ok (s'', out') ∧ out'.length = hd.len.val ∧
          PairInv num IA IB s'' (H ++ [.down (.unit hd.requested out'.val)]) := by
    intro t s₀ hd e1 e2 n1 n2 tu k out hl
    obtain ⟨t', out', ee, l', j'⟩ := k out hl
    refine ⟨{ s₀ with first := t', turn := .Second }, out', ?_, l', _, h₂, j', ?_, ?_⟩
    · simp [layer.Pair.Insts.Fictionet_coreLayerLayerClause0_BelowClause0_AboveEitherClause0_RequestedPairRefusalEither.emit, tu, e1, ee]
    · simpa [e2] using i₂
    · simpa [n1, n2, Ev.lift, Item.lift] using Merge.first [.down (.unit hd.requested out'.val)] mg
        (by simp)
  have viaSecond : ∀ (t : B) (s₀ : layer.Pair A B) (hd : layer.Header Rd), s₀.second = t →
      s₀.first = s.first → s₀.first_number = s.first_number →
      s₀.second_number = s.second_number → s₀.turn = .Second →
      (∀ out : Slice U8, out.length = hd.len.val → ∃ s'' out', lb.emit t now out = ok (s'', out') ∧
        out'.length = hd.len.val ∧ IB s'' (h₂ ++ [.down (.unit hd.requested out'.val)])) →
      ∀ out : Slice U8, out.length = hd.len.val →
        ∃ s'' out', (pair la lb num).emit s₀ now out = ok (s'', out') ∧ out'.length = hd.len.val ∧
          PairInv num IA IB s'' (H ++ [.down (.unit hd.requested out'.val)]) := by
    intro t s₀ hd e2 e1 n1 n2 tu k out hl
    obtain ⟨t', out', ee, l', j'⟩ := k out hl
    refine ⟨{ s₀ with second := t', turn := .First }, out', ?_, l', h₁, _, ?_, j', ?_⟩
    · simp [layer.Pair.Insts.Fictionet_coreLayerLayerClause0_BelowClause0_AboveEitherClause0_RequestedPairRefusalEither.emit, tu, e2, ee]
    · simpa [e1] using i₁
    · simpa [n1, n2, Ev.lift, Item.lift] using Merge.second [.down (.unit hd.requested out'.val)] mg
        (by simp)
  cases ht : s.turn with
  | First =>
    obtain ⟨o₁, s₁, ep₁, j₁, k₁⟩ := hA.prepare now i₁
    cases o₁ with
    | some hd₁ =>
      refine ⟨some hd₁, { s with first := s₁, turn := .First }, ?_, ⟨h₁, h₂, j₁, i₂, mg⟩, ?_⟩
      · simp [layer.Pair.Insts.Fictionet_coreLayerLayerClause0_BelowClause0_AboveEitherClause0_RequestedPairRefusalEither.prepare, ht, ep₁]
      · rintro hd ⟨⟩
        obtain ⟨bd, k⟩ := k₁ hd₁ rfl
        exact ⟨le_max_of_le_left bd, viaFirst s₁ _ hd₁ rfl rfl rfl rfl rfl k⟩
    | none =>
      obtain ⟨o₂, s₂, ep₂, j₂, k₂⟩ := hB.prepare now i₂
      cases o₂ with
      | none =>
        refine ⟨none, { s with first := s₁, second := s₂, turn := .First }, ?_,
          ⟨h₁, h₂, j₁, j₂, mg⟩, fun hd h => by cases h⟩
        simp [layer.Pair.Insts.Fictionet_coreLayerLayerClause0_BelowClause0_AboveEitherClause0_RequestedPairRefusalEither.prepare, ht, ep₁, ep₂]
      | some hd₂ =>
        refine ⟨some hd₂, { s with first := s₁, second := s₂, turn := .Second }, ?_,
          ⟨h₁, h₂, j₁, j₂, mg⟩, ?_⟩
        · simp [layer.Pair.Insts.Fictionet_coreLayerLayerClause0_BelowClause0_AboveEitherClause0_RequestedPairRefusalEither.prepare, ht, ep₁, ep₂]
        · rintro hd ⟨⟩
          obtain ⟨bd, k⟩ := k₂ hd₂ rfl
          refine ⟨le_max_of_le_right bd, fun out hl => ?_⟩
          obtain ⟨t', out', ee, l', j'⟩ := k out hl
          refine ⟨{ s with first := s₁, second := t', turn := .First }, out', ?_, l', h₁, _, j₁, j', ?_⟩
          · simp [layer.Pair.Insts.Fictionet_coreLayerLayerClause0_BelowClause0_AboveEitherClause0_RequestedPairRefusalEither.emit, ee]
          · simpa [Ev.lift, Item.lift] using Merge.second [.down (.unit hd₂.requested out'.val)] mg
              (by simp)
  | Second =>
    obtain ⟨o₂, s₂, ep₂, j₂, k₂⟩ := hB.prepare now i₂
    cases o₂ with
    | some hd₂ =>
      refine ⟨some hd₂, { s with second := s₂, turn := .Second }, ?_, ⟨h₁, h₂, i₁, j₂, mg⟩, ?_⟩
      · simp [layer.Pair.Insts.Fictionet_coreLayerLayerClause0_BelowClause0_AboveEitherClause0_RequestedPairRefusalEither.prepare, ht, ep₂]
      · rintro hd ⟨⟩
        obtain ⟨bd, k⟩ := k₂ hd₂ rfl
        exact ⟨le_max_of_le_right bd, viaSecond s₂ _ hd₂ rfl rfl rfl rfl rfl k⟩
    | none =>
      obtain ⟨o₁, s₁, ep₁, j₁, k₁⟩ := hA.prepare now i₁
      cases o₁ with
      | none =>
        refine ⟨none, { s with first := s₁, second := s₂, turn := .Second }, ?_,
          ⟨h₁, h₂, j₁, j₂, mg⟩, fun hd h => by cases h⟩
        simp [layer.Pair.Insts.Fictionet_coreLayerLayerClause0_BelowClause0_AboveEitherClause0_RequestedPairRefusalEither.prepare, ht, ep₁, ep₂]
      | some hd₁ =>
        refine ⟨some hd₁, { s with first := s₁, second := s₂, turn := .First }, ?_,
          ⟨h₁, h₂, j₁, j₂, mg⟩, ?_⟩
        · simp [layer.Pair.Insts.Fictionet_coreLayerLayerClause0_BelowClause0_AboveEitherClause0_RequestedPairRefusalEither.prepare, ht, ep₁, ep₂]
        · rintro hd ⟨⟩
          obtain ⟨bd, k⟩ := k₁ hd₁ rfl
          refine ⟨le_max_of_le_left bd, fun out hl => ?_⟩
          obtain ⟨t', out', ee, l', j'⟩ := k out hl
          refine ⟨{ s with first := t', second := s₂, turn := .Second }, out', ?_, l', _, h₂, j', j₂, ?_⟩
          · simp [layer.Pair.Insts.Fictionet_coreLayerLayerClause0_BelowClause0_AboveEitherClause0_RequestedPairRefusalEither.emit, ee]
          · simpa [Ev.lift, Item.lift] using Merge.first [.down (.unit hd₁.requested out'.val)] mg
              (by simp)

/-- A pair is lawful when both its layers are and the number of every item
from below can be read. -/
theorem pair_lawful (hA : Lawful la bA IA) (hB : Lawful lb bB IB)
    (total : ∀ x, ∃ n, num.number x = ok n) :
    Lawful (pair la lb num) (max bA bB) (PairInv num IA IB) where
  arrive now b o inv := pair_arrive hA hB total now b o inv
  header rq inv := pair_header hA hB rq inv
  want now rq inv := pair_want hA hB now rq inv
  prepare now inv := pair_prepare hA hB now inv
  wake inv := pair_wake hA hB inv

end Pair2

/-! ## Every state the calls bring a join to -/

section ReachJoin

variable {S Bl Ab Rq Rd Rf Ur : Type}

/-- A lawful layer, whose refusals of what it handed up keep some
invariant state, keeps one in every state the calls bring it to. -/
theorem Lawful.reach {m : layer.Layer S Bl Ab Rq Rd Rf Ur} {bound : Nat}
    {Inv : S → List (Ev Bl Ab Rq Ur Rd Rf) → Prop} (hm : Lawful m bound Inv)
    (hr : ∀ {s h s' s''} (now : U64) (b : Bl) (o : Slice U8) (rg : layer.Range Ab) (why : Ur),
      Inv s h → m.arrive s now b o = ok (.Up rg, s') → m.refused s' now b o why = ok s'' →
      ∃ h', Inv s'' h')
    {s₀ s : S} (run : Reach m s₀ s) {h : List (Ev Bl Ab Rq Ur Rd Rf)} (i : Inv s₀ h) :
    ∃ h', Inv s h' := by
  induction run with
  | start => exact ⟨h, i⟩
  | arrive _ e ih =>
    obtain ⟨h₁, i₁⟩ := ih
    obtain ⟨a, s', e', -, j⟩ := hm.arrive _ _ _ i₁
    rw [e] at e'
    simp only [ok.injEq, Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    exact ⟨_, j⟩
  | refused _ ea er ih =>
    obtain ⟨h₁, i₁⟩ := ih
    exact hr _ _ _ _ _ i₁ ea er
  | want _ e ih =>
    obtain ⟨h₁, i₁⟩ := ih
    obtain ⟨s', e', j⟩ := hm.want _ _ i₁
    rw [e] at e'
    simp only [ok.injEq] at e'
    subst e'
    exact ⟨_, j⟩
  | prepare _ e ih =>
    obtain ⟨h₁, i₁⟩ := ih
    obtain ⟨o, s', e', j, -⟩ := hm.prepare _ i₁
    rw [e] at e'
    simp only [ok.injEq, Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    exact ⟨_, j⟩
  | emit _ ep hl ee ih =>
    obtain ⟨h₁, i₁⟩ := ih
    obtain ⟨o, s', e', -, k⟩ := hm.prepare _ i₁
    rw [ep] at e'
    simp only [ok.injEq, Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    obtain ⟨-, k⟩ := k _ rfl
    obtain ⟨s'', out', ee', -, j⟩ := k _ hl
    rw [ee] at ee'
    simp only [ok.injEq, Prod.mk.injEq] at ee'
    obtain ⟨rfl, rfl⟩ := ee'
    exact ⟨_, j⟩
  | wrap _ eh hl ew ih =>
    obtain ⟨h₁, i₁⟩ := ih
    obtain ⟨o, eh', k⟩ := hm.header _ i₁
    rw [eh] at eh'
    simp only [ok.injEq] at eh'
    subst eh'
    obtain ⟨-, k⟩ := k _ rfl
    obtain ⟨s', out', ew', -, -, j⟩ := k _ _ hl
    rw [ew] at ew'
    simp only [ok.injEq, Prod.mk.injEq] at ew'
    obtain ⟨rfl, rfl⟩ := ew'
    exact ⟨_, j⟩

/-- A lawful chain keeps its invariant through a refusal from above: it
leaves its state as the arrival left it. -/
theorem chain_refused_reach {L U Ab' Rq' Ur' : Type} {lo : layer.Layer L Bl Ab Rq Rd Rf Ur}
    {up : layer.Layer U Ab Ab' Rq' Rq Ur Ur'} {bound : Nat}
    {Inv : layer.Chain L U Rq → List (Ev Bl Ab' Rq' Ur' Rd Rf) → Prop}
    (hm : Lawful (layer.Chain.Insts.Fictionet_coreLayerLayer up lo) bound Inv)
    {s : layer.Chain L U Rq} {h : List (Ev Bl Ab' Rq' Ur' Rd Rf)} {s' s'' : layer.Chain L U Rq}
    (now : U64) (b : Bl) (o : Slice U8) (rg : layer.Range Ab') (why : Ur') (i : Inv s h)
    (ea : (layer.Chain.Insts.Fictionet_coreLayerLayer up lo).arrive s now b o = ok (.Up rg, s'))
    (er : (layer.Chain.Insts.Fictionet_coreLayerLayer up lo).refused s' now b o why = ok s'') :
    ∃ h', Inv s'' h' := by
  rw [chain_refused_keeps] at er
  simp only [ok.injEq] at er
  subst er
  obtain ⟨a, s₁, e, -, j⟩ := hm.arrive now b o i
  rw [ea] at e
  simp only [ok.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  exact ⟨_, j⟩

end ReachJoin

section Whole

variable {E₁ B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ E₄ B₄ U₄ W₄ D₄ : Type}

/-- Two parts joined by calls, each meeting its own RFC spec: each part's
log is allowed by its own RFC spec, took exactly what crossed its sides,
read, and made exactly what it handed over, and the parts are linked. -/
structure Joined {Bl Ab Ab' Rq Rq' Rd Rf Ur Ur' : Type} (r₁ : Rfc E₁ B₁ U₁ W₁ D₁)
    (rd₁ : Reading B₁ U₁ W₁ D₁ (Bl × List U8) (Ab × List U8) (Item Rq Ur) (Item Rd Rf))
    (r₂ : Rfc E₂ B₂ U₂ W₂ D₂)
    (rd₂ : Reading B₂ U₂ W₂ D₂ (Ab × List U8) (Ab' × List U8) (Item Rq' Ur') (Item Rq Ur))
    (l₁ : List E₁) (h₁ : List (Ev Bl Ab Rq Ur Rd Rf)) (l₂ : List E₂)
    (h₂ : List (Ev Ab Ab' Rq' Ur' Rq Ur)) : Prop where
  lower : Kept r₁ rd₁ l₁ h₁
  upper : Kept r₂ rd₂ l₂ h₂
  linked : Linked h₁ h₂

/-- A lower part joined by calls to a pair of upper parts, each meeting its
own RFC spec: each part's log is allowed by its own RFC spec, took exactly
what crossed its sides, read, and made exactly what it handed over; what
the lower part handed up is what the pair took, what it took from above is
what the pair handed down, and what crossed the pair is a merge of what
crossed its two parts by the numbers `n₁` and `n₂`. -/
structure JoinedPair {Bl Ab Ab' Rq Rq₁ Rq₂ Rd Rf Rf' Ur₁ Ur₂ : Type}
    (pass : List (Item Rq (layer.PairRefusal Rf')) → List (Item Rq (layer.PairRefusal Rf')))
    (r : Rfc E₁ B₁ U₁ W₁ D₁)
    (rd : Reading B₁ U₁ W₁ D₁ (Bl × List U8) (Ab × List U8) (Item Rq (layer.PairRefusal Rf'))
      (Item Rd Rf))
    (r₃ : Rfc E₃ B₃ U₃ W₃ D₃)
    (rd₃ : Reading B₃ U₃ W₃ D₃ (Ab × List U8) (Ab' × List U8) (Item Rq₁ Ur₁) (Item Rq Rf'))
    (r₄ : Rfc E₄ B₄ U₄ W₄ D₄)
    (rd₄ : Reading B₄ U₄ W₄ D₄ (Ab × List U8) (Ab' × List U8) (Item Rq₂ Ur₂) (Item Rq Rf'))
    (num : layer.Number Ab) (n₁ n₂ : U32) (l : List E₁)
    (h : List (Ev Bl Ab Rq (layer.PairRefusal Rf') Rd Rf)) (l₃ : List E₃)
    (h₃ : List (Ev Ab Ab' Rq₁ Ur₁ Rq Rf')) (l₄ : List E₄) (h₄ : List (Ev Ab Ab' Rq₂ Ur₂ Rq Rf'))
    (H : List (Ev Ab Ab' (layer.Either Rq₁ Rq₂) (layer.Either Ur₁ Ur₂) Rq (layer.PairRefusal Rf'))) :
    Prop where
  lower : Kept r rd l h
  first : Kept r₃ rd₃ l₃ h₃
  second : Kept r₄ rd₄ l₄ h₄
  linked : LinkedBy pass h H
  merge : Merge num n₁ n₂ H h₃ h₄

/-- Read in RFC terms: what the upper part's events took from below is its
reading of the very items the lower part's events made up, and what the
lower part's events took from above is its reading of the very items the
upper part's events made down. -/
theorem Joined.rfc {Bl Ab Ab' Rq Rq' Rd Rf Ur Ur' : Type} {r₁ : Rfc E₁ B₁ U₁ W₁ D₁}
    {rd₁ : Reading B₁ U₁ W₁ D₁ (Bl × List U8) (Ab × List U8) (Item Rq Ur) (Item Rd Rf)}
    {r₂ : Rfc E₂ B₂ U₂ W₂ D₂}
    {rd₂ : Reading B₂ U₂ W₂ D₂ (Ab × List U8) (Ab' × List U8) (Item Rq' Ur') (Item Rq Ur)}
    {l₁ : List E₁} {h₁ : List (Ev Bl Ab Rq Ur Rd Rf)} {l₂ : List E₂}
    {h₂ : List (Ev Ab Ab' Rq' Ur' Rq Ur)} (j : Joined r₁ rd₁ r₂ rd₂ l₁ h₁ l₂ h₂) :
    (l₂.flatMap r₂.below = tookBelow rd₂ [] h₂ ∧ List.Forall₂ rd₁.up (belows h₂) (r₁.madeUp l₁)) ∧
    (l₁.flatMap r₁.above = tookAbove rd₁ [] h₁ ∧
      List.Forall₂ rd₂.down (aboves h₁) (r₂.madeDown l₂)) := by
  refine ⟨⟨j.upper.below, ?_⟩, ⟨j.lower.above, ?_⟩⟩
  · rw [← j.linked.up]; exact j.lower.up
  · rw [j.linked.down]; exact j.upper.down

variable {L U Bl Ab Ab' Rq Rq' Rd Rf Ur Ur' : Type}

/-- **Two layers chained.** A lower and an upper layer, each meeting its own
RFC spec, chained: every state the calls bring the chain to, from two
layers just built, has the two parts joined. -/
theorem chain_reach_joined {lo : layer.Layer L Bl Ab Rq Rd Rf Ur}
    {up : layer.Layer U Ab Ab' Rq' Rq Ur Ur'} {r₁ : Rfc E₁ B₁ U₁ W₁ D₁}
    {rd₁ : Reading B₁ U₁ W₁ D₁ (Bl × List U8) (Ab × List U8) (Item Rq Ur) (Item Rd Rf)}
    {r₂ : Rfc E₂ B₂ U₂ W₂ D₂}
    {rd₂ : Reading B₂ U₂ W₂ D₂ (Ab × List U8) (Ab' × List U8) (Item Rq' Ur') (Item Rq Ur)}
    {b₁ b₂ : Nat} {Rel₁ : L → List E₁ → List (Ev Bl Ab Rq Ur Rd Rf) → Prop}
    {Rel₂ : U → List E₂ → List (Ev Ab Ab' Rq' Ur' Rq Ur) → Prop}
    (m₁ : MeetsRfc lo r₁ rd₁ b₁ id Rel₁) (m₂ : MeetsRfc up r₂ rd₂ b₂ id Rel₂) (hb : b₁ + b₂ ≤ Usize.max)
    {s₀ : layer.Chain L U Rq} (start₁ : Rel₁ s₀.lower [] []) (start₂ : Rel₂ s₀.upper [] [])
    {s : layer.Chain L U Rq} (run : Reach (layer.Chain.Insts.Fictionet_coreLayerLayer up lo) s₀ s) :
    ∃ l₁ h₁ l₂ h₂, Rel₁ s.lower l₁ h₁ ∧ Rel₂ s.upper l₂ h₂ ∧
      Joined r₁ rd₁ r₂ rd₂ l₁ h₁ l₂ h₂ := by
  have hc := chain_lawful m₁.lawful m₁.answers m₂.lawful hb
  obtain ⟨H, h₁, h₂, ⟨l₁, rel₁⟩, ⟨l₂, rel₂⟩, lk, -⟩ :=
    hc.reach (fun now b o rg why i ea er => chain_refused_reach hc now b o rg why i ea er) run
      (h := []) ⟨[], [], ⟨[], start₁⟩, ⟨[], start₂⟩, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
  exact ⟨l₁, h₁, l₂, h₂, rel₁, rel₂, m₁.kept rel₁, m₂.kept rel₂, lk⟩

variable {A B Rq₁ Rq₂ Rf' Ur₁ Ur₂ : Type}

/-- **A layer under a pair.** A lower layer and two upper layers side by
side over it, each meeting its own RFC spec: every state the calls bring
`Chain lower (Pair first second)` to, from layers just built, has the three
parts joined, each upper layer having received exactly the items whose
number is its own (`Merge.belows_first`, `Merge.belows_second`). -/
theorem chain_pair_reach_joined {lo : layer.Layer L Bl Ab Rq Rd Rf (layer.PairRefusal Rf')}
    {la : layer.Layer A Ab Ab' Rq₁ Rq Rf' Ur₁} {lb : layer.Layer B Ab Ab' Rq₂ Rq Rf' Ur₂}
    {num : layer.Number Ab} {r : Rfc E₁ B₁ U₁ W₁ D₁}
    {rd : Reading B₁ U₁ W₁ D₁ (Bl × List U8) (Ab × List U8) (Item Rq (layer.PairRefusal Rf'))
      (Item Rd Rf)}
    {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
    {rd₃ : Reading B₃ U₃ W₃ D₃ (Ab × List U8) (Ab' × List U8) (Item Rq₁ Ur₁) (Item Rq Rf')}
    {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
    {rd₄ : Reading B₄ U₄ W₄ D₄ (Ab × List U8) (Ab' × List U8) (Item Rq₂ Ur₂) (Item Rq Rf')}
    {b b₃ b₄ : Nat} {Rel : L → List E₁ → List (Ev Bl Ab Rq (layer.PairRefusal Rf') Rd Rf) → Prop}
    {Rel₃ : A → List E₃ → List (Ev Ab Ab' Rq₁ Ur₁ Rq Rf') → Prop}
    {Rel₄ : B → List E₄ → List (Ev Ab Ab' Rq₂ Ur₂ Rq Rf') → Prop}
    (m : MeetsRfc lo r rd b id Rel) (m₃ : MeetsRfc la r₃ rd₃ b₃ id Rel₃) (m₄ : MeetsRfc lb r₄ rd₄ b₄ id Rel₄)
    (total : ∀ x, ∃ n, num.number x = ok n) (hb : b + max b₃ b₄ ≤ Usize.max)
    {s₀ : layer.Chain L (layer.Pair A B) Rq} (start : Rel s₀.lower [] [])
    (start₃ : Rel₃ s₀.upper.first [] []) (start₄ : Rel₄ s₀.upper.second [] [])
    {s : layer.Chain L (layer.Pair A B) Rq}
    (run : Reach (layer.Chain.Insts.Fictionet_coreLayerLayer (pair la lb num) lo) s₀ s) :
    ∃ l h l₃ h₃ l₄ h₄ H, Rel s.lower l h ∧ Rel₃ s.upper.first l₃ h₃ ∧ Rel₄ s.upper.second l₄ h₄ ∧
      JoinedPair id r rd r₃ rd₃ r₄ rd₄ num s.upper.first_number s.upper.second_number
        l h l₃ h₃ l₄ h₄ H := by
  have hc := chain_lawful m.lawful m.answers (pair_lawful m₃.lawful m₄.lawful total) hb
  obtain ⟨-, h, H, ⟨l, rel⟩, ⟨h₃, h₄, ⟨l₃, rel₃⟩, ⟨l₄, rel₄⟩, mg⟩, lk, -⟩ :=
    hc.reach (fun now b o rg why i ea er => chain_refused_reach hc now b o rg why i ea er) run
      (h := []) ⟨[], [], ⟨[], start⟩, ⟨[], [], ⟨[], start₃⟩, ⟨[], start₄⟩, .nil⟩, ⟨rfl, rfl⟩, rfl,
        rfl, rfl, rfl⟩
  exact ⟨l, h, l₃, h₃, l₄, h₄, H, rel, rel₃, rel₄, m.kept rel, m₃.kept rel₃, m₄.kept rel₄, lk, mg⟩

variable {L₂ Ab₂ Rq₀ : Type}

/-- **The four-layer stack.** A link-like layer `l₁`, a network-like layer
`l₂` over it, and two transport-like layers `u₁` and `u₂` side by side over
`l₂`, each meeting its own RFC spec, stacked as
`Chain l₁ (Chain l₂ (Pair u₁ u₂))`: every state the calls bring the stack
to, from layers just built, has every part's log allowed by its own RFC
spec, taking exactly what crossed its sides, read, and making exactly what
it handed over; `l₁` and `l₂` joined; `l₂` joined to the pair, each of `u₁`
and `u₂` having received exactly the items whose number is its own. Nothing
here names a protocol, and nothing relates two RFC specs. -/
theorem stack_reach_joined {l₁ : layer.Layer L Bl Ab Rq Rd Rf Ur}
    {l₂ : layer.Layer L₂ Ab Ab₂ Rq₀ Rq Ur (layer.PairRefusal Rf')}
    {u₁ : layer.Layer A Ab₂ Ab' Rq₁ Rq₀ Rf' Ur₁} {u₂ : layer.Layer B Ab₂ Ab' Rq₂ Rq₀ Rf' Ur₂}
    {num : layer.Number Ab₂}
    {r₁ : Rfc E₁ B₁ U₁ W₁ D₁}
    {rd₁ : Reading B₁ U₁ W₁ D₁ (Bl × List U8) (Ab × List U8) (Item Rq Ur) (Item Rd Rf)}
    {r₂ : Rfc E₂ B₂ U₂ W₂ D₂}
    {rd₂ : Reading B₂ U₂ W₂ D₂ (Ab × List U8) (Ab₂ × List U8) (Item Rq₀ (layer.PairRefusal Rf'))
      (Item Rq Ur)}
    {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
    {rd₃ : Reading B₃ U₃ W₃ D₃ (Ab₂ × List U8) (Ab' × List U8) (Item Rq₁ Ur₁) (Item Rq₀ Rf')}
    {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
    {rd₄ : Reading B₄ U₄ W₄ D₄ (Ab₂ × List U8) (Ab' × List U8) (Item Rq₂ Ur₂) (Item Rq₀ Rf')}
    {b₁ b₂ b₃ b₄ : Nat}
    {Rel₁ : L → List E₁ → List (Ev Bl Ab Rq Ur Rd Rf) → Prop}
    {Rel₂ : L₂ → List E₂ → List (Ev Ab Ab₂ Rq₀ (layer.PairRefusal Rf') Rq Ur) → Prop}
    {Rel₃ : A → List E₃ → List (Ev Ab₂ Ab' Rq₁ Ur₁ Rq₀ Rf') → Prop}
    {Rel₄ : B → List E₄ → List (Ev Ab₂ Ab' Rq₂ Ur₂ Rq₀ Rf') → Prop}
    (m₁ : MeetsRfc l₁ r₁ rd₁ b₁ id Rel₁) (m₂ : MeetsRfc l₂ r₂ rd₂ b₂ id Rel₂)
    (m₃ : MeetsRfc u₁ r₃ rd₃ b₃ id Rel₃) (m₄ : MeetsRfc u₂ r₄ rd₄ b₄ id Rel₄)
    (total : ∀ x, ∃ n, num.number x = ok n) (hb : b₁ + (b₂ + max b₃ b₄) ≤ Usize.max)
    {s₀ : layer.Chain L (layer.Chain L₂ (layer.Pair A B) Rq₀) Rq}
    (start₁ : Rel₁ s₀.lower [] []) (start₂ : Rel₂ s₀.upper.lower [] [])
    (start₃ : Rel₃ s₀.upper.upper.first [] []) (start₄ : Rel₄ s₀.upper.upper.second [] [])
    {s : layer.Chain L (layer.Chain L₂ (layer.Pair A B) Rq₀) Rq}
    (run : Reach (layer.Chain.Insts.Fictionet_coreLayerLayer
      (layer.Chain.Insts.Fictionet_coreLayerLayer (pair u₁ u₂ num) l₂) l₁) s₀ s) :
    ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
      Rel₁ s.lower g₁ h₁ ∧ Rel₂ s.upper.lower g₂ h₂ ∧ Rel₃ s.upper.upper.first g₃ h₃ ∧
      Rel₄ s.upper.upper.second g₄ h₄ ∧
      Joined r₁ rd₁ r₂ rd₂ g₁ h₁ g₂ h₂ ∧
      JoinedPair id r₂ rd₂ r₃ rd₃ r₄ rd₄ num s.upper.upper.first_number s.upper.upper.second_number
        g₂ h₂ g₃ h₃ g₄ h₄ H := by
  have hi := chain_lawful m₂.lawful m₂.answers (pair_lawful m₃.lawful m₄.lawful total)
    (by omega)
  have hc := chain_lawful m₁.lawful m₁.answers hi hb
  obtain ⟨-, h₁, hI, ⟨g₁, rel₁⟩, ⟨h₂, H, ⟨g₂, rel₂⟩, ⟨h₃, h₄, ⟨g₃, rel₃⟩, ⟨g₄, rel₄⟩, mg⟩, lk₂,
      eb, ed, -, -⟩, lk₁, -⟩ :=
    hc.reach (fun now b o rg why i ea er => chain_refused_reach hc now b o rg why i ea er) run
      (h := []) ⟨[], [], ⟨[], start₁⟩,
        ⟨[], [], ⟨[], start₂⟩, ⟨[], [], ⟨[], start₃⟩, ⟨[], start₄⟩, .nil⟩, ⟨rfl, rfl⟩, rfl, rfl,
          rfl, rfl⟩,
        ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
  refine ⟨g₁, h₁, g₂, h₂, g₃, h₃, g₄, h₄, H, rel₁, rel₂, rel₃, rel₄,
    ⟨m₁.kept rel₁, m₂.kept rel₂, ⟨lk₁.up.trans eb, lk₁.down.trans ed⟩⟩,
    m₂.kept rel₂, m₃.kept rel₃, m₄.kept rel₄, lk₂, mg⟩

/-- **The four-layer stack as the interface builds it.** The same four
layers stacked as `Chain (Chain l₁ l₂) (Pair u₁ u₂)`, the shape
`net/src/iface.rs` builds: every state the calls bring it to, from layers
just built, has every part's log allowed by its own RFC spec, taking
exactly what crossed its sides, read, and making exactly what it handed
over; `l₁` and `l₂` joined; what `l₂` handed up is what the pair took, each
of `u₁` and `u₂` having received exactly the items whose number is its own;
and what `l₂` took from above is the units the pair handed down, and only
those (`units`): every refusal the pair hands down (an upper layer's, or
its own `Neither`) is dropped by `Chain l₁ l₂` (`chain_refused_keeps`), and
`l₂` never takes it. `stack_reach_joined` is the full join, for the shape
`Chain l₁ (Chain l₂ (Pair u₁ u₂))`. -/
theorem iface_reach_joined {l₁ : layer.Layer L Bl Ab Rq Rd Rf Ur}
    {l₂ : layer.Layer L₂ Ab Ab₂ Rq₀ Rq Ur (layer.PairRefusal Rf')}
    {u₁ : layer.Layer A Ab₂ Ab' Rq₁ Rq₀ Rf' Ur₁} {u₂ : layer.Layer B Ab₂ Ab' Rq₂ Rq₀ Rf' Ur₂}
    {num : layer.Number Ab₂}
    {r₁ : Rfc E₁ B₁ U₁ W₁ D₁}
    {rd₁ : Reading B₁ U₁ W₁ D₁ (Bl × List U8) (Ab × List U8) (Item Rq Ur) (Item Rd Rf)}
    {r₂ : Rfc E₂ B₂ U₂ W₂ D₂}
    {rd₂ : Reading B₂ U₂ W₂ D₂ (Ab × List U8) (Ab₂ × List U8) (Item Rq₀ (layer.PairRefusal Rf'))
      (Item Rq Ur)}
    {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
    {rd₃ : Reading B₃ U₃ W₃ D₃ (Ab₂ × List U8) (Ab' × List U8) (Item Rq₁ Ur₁) (Item Rq₀ Rf')}
    {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
    {rd₄ : Reading B₄ U₄ W₄ D₄ (Ab₂ × List U8) (Ab' × List U8) (Item Rq₂ Ur₂) (Item Rq₀ Rf')}
    {b₁ b₂ b₃ b₄ : Nat}
    {Rel₁ : L → List E₁ → List (Ev Bl Ab Rq Ur Rd Rf) → Prop}
    {Rel₂ : L₂ → List E₂ → List (Ev Ab Ab₂ Rq₀ (layer.PairRefusal Rf') Rq Ur) → Prop}
    {Rel₃ : A → List E₃ → List (Ev Ab₂ Ab' Rq₁ Ur₁ Rq₀ Rf') → Prop}
    {Rel₄ : B → List E₄ → List (Ev Ab₂ Ab' Rq₂ Ur₂ Rq₀ Rf') → Prop}
    (m₁ : MeetsRfc l₁ r₁ rd₁ b₁ id Rel₁) (m₂ : MeetsRfc l₂ r₂ rd₂ b₂ id Rel₂)
    (m₃ : MeetsRfc u₁ r₃ rd₃ b₃ id Rel₃) (m₄ : MeetsRfc u₂ r₄ rd₄ b₄ id Rel₄)
    (total : ∀ x, ∃ n, num.number x = ok n) (hb : b₁ + b₂ + max b₃ b₄ ≤ Usize.max)
    {s₀ : layer.Chain (layer.Chain L L₂ Rq) (layer.Pair A B) Rq₀}
    (start₁ : Rel₁ s₀.lower.lower [] []) (start₂ : Rel₂ s₀.lower.upper [] [])
    (start₃ : Rel₃ s₀.upper.first [] []) (start₄ : Rel₄ s₀.upper.second [] [])
    {s : layer.Chain (layer.Chain L L₂ Rq) (layer.Pair A B) Rq₀}
    (run : Reach (layer.Chain.Insts.Fictionet_coreLayerLayer (pair u₁ u₂ num)
      (layer.Chain.Insts.Fictionet_coreLayerLayer l₂ l₁)) s₀ s) :
    ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
      Rel₁ s.lower.lower g₁ h₁ ∧ Rel₂ s.lower.upper g₂ h₂ ∧ Rel₃ s.upper.first g₃ h₃ ∧
      Rel₄ s.upper.second g₄ h₄ ∧
      Joined r₁ rd₁ r₂ rd₂ g₁ h₁ g₂ h₂ ∧
      JoinedPair units r₂ rd₂ r₃ rd₃ r₄ rd₄ num s.upper.first_number s.upper.second_number
        g₂ h₂ g₃ h₃ g₄ h₄ H := by
  have hC := chain_lawful m₁.lawful m₁.answers m₂.lawful (by omega)
  have hP := pair_lawful m₃.lawful m₄.lawful total
  have hc := chain_lawful_by pass_units hC (chain_refuses_units hC) hP hb
  obtain ⟨-, hC', H, ⟨h₁, h₂, ⟨g₁, rel₁⟩, ⟨g₂, rel₂⟩, lk₁, -, -, eu, ea⟩,
      ⟨h₃, h₄, ⟨g₃, rel₃⟩, ⟨g₄, rel₄⟩, mg⟩, lk, -⟩ :=
    hc.reach (fun now b o rg why i ea er => chain_refused_reach hc now b o rg why i ea er) run
      (h := []) ⟨[], [], ⟨[], [], ⟨[], start₁⟩, ⟨[], start₂⟩, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl⟩,
        ⟨[], [], ⟨[], start₃⟩, ⟨[], start₄⟩, .nil⟩, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
  exact ⟨g₁, h₁, g₂, h₂, g₃, h₃, g₄, h₄, H, rel₁, rel₂, rel₃, rel₄,
    ⟨m₁.kept rel₁, m₂.kept rel₂, lk₁⟩,
    ⟨m₂.kept rel₂, m₃.kept rel₃, m₄.kept rel₄, ⟨eu.symm.trans lk.up, ea.symm.trans lk.down⟩, mg⟩⟩

end Whole

#print axioms MeetsRfc.lawful
#print axioms MeetsRfc.answers
#print axioms chain_lawful
#print axioms chain_refused_keeps
#print axioms pair_lawful
#print axioms Merge.belows_first
#print axioms Merge.belows_second
#print axioms Lawful.reach
#print axioms Joined.rfc
#print axioms chain_reach_joined
#print axioms chain_pair_reach_joined
#print axioms stack_reach_joined
#print axioms chain_lawful_by
#print axioms chain_refuses_units
#print axioms iface_reach_joined

end Calls
end Machines
