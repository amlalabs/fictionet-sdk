module
public import FictionetCore
public import LayerRfc
@[expose] public section

/-! # Layers of calls joined: `Chain` and `Pair`

`LayerRfc.lean` says what it is for one layer of calls to meet its RFC
spec (`Calls.MeetsRfc`). This file joins layers by the translated `Chain`
and `Pair` of `core/src/layer.rs`, with nothing about any named pair of
protocols. No spec or theorem here relates two RFC specs: each part keeps
its own (`Calls.Kept`), and the parts meet only in the records the calls
pass between them, which the joins pass on unchanged (the record a lower
layer hands up is what the upper layer takes, the unit an upper layer
writes is what the lower layer takes, and a refusal reaches the layer that
handed up the record it holds).

**What the joins need of a part (`Lawful`, `Answers`).** The item-level
half of `Calls.MeetsRfc`: every call returns, what crossed grows by what
the call passed, a record from below is taken or, only then answered
`Done`, offered and left (`MeetsRfc.lawful`); and that a refusal of the
record it handed up, right after it handed it up, is taken
(`MeetsRfc.answers`).

**A chain (`chain_lawful`, `chain_answers`).** `Chain lower upper` keeps
`ChainInv`: each part keeps its own invariant over what crossed its own
sides, and the two are `Linked`: the records the lower layer handed up are
what was offered to the upper layer from below (taken or not), and what the
lower layer took from above is what the upper layer handed down, refusals
included. With calls nothing is in transit, so both are equalities. The
chain's own sides are the lower layer's below and down and the upper
layer's up and above; its API is the upper layer's (`chainApi`). A refusal
the upper layer answers holds the record the lower handed it, by the
upper's `back`, which is the lower's `backUp`: the two are one relation on
the record the two exchange. A chain takes a refusal of what it handed up as
its upper layer does: `Chain::refused` gives it to the upper layer
(`chain_answers`). So a chain is a part like any other, as a lower or an
upper layer, and chains nest on either side.

**A pair (`pair_lawful`, `pair_answers`).** `Pair first second` keeps
`PairInv`: what crossed the pair's sides is a `Merge` of what crossed each
layer's, each layer's items in its own order, and every record offered from
below went to the layer its number names (core's `Routed`), the first layer
when both carry it, or was refused with `Neither`, which holds it, when
neither does. So each upper layer was offered exactly the records whose
number is its own (`Merge.arrivals_first`, `Merge.arrivals_second`); which
number means which protocol is the lower layer's RFC rule, not the join's.
Its API is either layer's (`pairApi`). A refusal from above goes to the
layer it names (`Pair::refused` routes by `Either`); it holds the record
that layer handed up (`pairBackUp`).

**Whole stacks (`chain_reach_joined`, `chain_pair_reach_joined`,
`stack_reach_joined`, `iface_reach_joined`).** From the per-layer
`Calls.MeetsRfc` alone, every state the calls bring a stack to, from layers
just built, has each part's log allowed by its own RFC spec, taking exactly
what crossed its sides, read, and making exactly what it handed over
(`Calls.Kept`), with adjacent parts `Linked`: `Joined` and `JoinedPair`
package it. `Joined.rfc` reads it in RFC terms: what the upper part's
events took from below is its reading of the very records the lower part's
events made up (those it took), and what the lower part took from above is
the very items the upper part's events made down. `stack_reach_joined` is
the four-layer stack nested right, `Chain l₁ (Chain l₂ (Pair u₁ u₂))`;
`iface_reach_joined` is the shape `net/src/iface.rs` builds,
`Chain (Chain l₁ l₂) (Pair u₁ u₂)`, with the same joins, refusals and the
transports' API calls included.
-/

open Aeneas Aeneas.Std Result
open fictionet_core

namespace Machines
namespace Calls

/-! ## What the joins need of a part -/

section Contract

variable {S Bl Ab Rq Rd Rf Ur Q A : Type}

/-- Every call of `m` and its API returns, and from a state `Inv` relates
to what crossed `h`, it brings the layer to a state `Inv` relates to `h`
grown by what the call passed; a record from below is taken, or left only
with the answer `Done`; a refusal holds the record refused; lengths answered
are at most `bound`. -/
structure Lawful (m : layer.Takes S Bl Ab Rf Ur Rq Rd) (api : Api S Q A) (bound : Nat)
    (back : Rf → Bl → Prop) (Inv : S → List (Ev Bl Ab Rq Ur Rd Rf Q A) → Prop) : Prop where
  arrive : ∀ {s h} (now : U64) (b : Bl), Inv s h →
    ∃ a s', m.arrive s now b = ok (a, s') ∧ Hands back b a ∧
      (Inv s' (h ++ .below b :: answer a) ∨ (a = .Done ∧ Inv s' (h ++ [.offered b])))
  call : ∀ {s h} (now : U64) (q : Q), Inv s h →
    ∃ x s', api.call s now q = ok (x, s') ∧ Inv s' (h ++ [.above (.call q), .up (.answer x)])
  header : ∀ {s h} (rq : Rq), Inv s h → ∃ o, m.LayerInst.header s rq = ok o ∧
    ∀ hd, o = some hd → hd.len.val ≤ bound ∧ hd.least.val ≤ bound ∧
      ∀ (now : U64) (out : Slice U8), hd.len.val ≤ out.length →
        ∃ s' out', m.LayerInst.wrap s now rq out = ok (s', out') ∧ out'.length = out.length ∧
          out'.val.drop hd.len.val = out.val.drop hd.len.val ∧
          Inv s' (h ++ [.above (.unit rq (out.val.drop hd.len.val)),
            .down (.unit hd.requested (pad hd.least.val out'.val))])
  want : ∀ {s h} (now : U64) (rq : Rq), Inv s h →
    ∃ s', m.LayerInst.want s now rq = ok s' ∧ Inv s' h
  prepare : ∀ {s h} (now : U64), Inv s h → ∃ o s', m.LayerInst.prepare s now = ok (o, s') ∧
    Inv s' h ∧
    ∀ hd, o = some hd → hd.len.val ≤ bound ∧ ∀ out : Slice U8, out.length = hd.len.val →
      ∃ s'' out', m.LayerInst.emit s' now out = ok (s'', out') ∧ out'.length = hd.len.val ∧
        Inv s'' (h ++ [.down (.unit hd.requested out'.val)])
  wake : ∀ {s h}, Inv s h → ∃ w, m.LayerInst.wake s = ok w

/-- Right after an arrival `m` handed up, a refusal from above that holds
the record handed up (`backUp`) returns and is taken as an input from
above. -/
structure Answers (m : layer.Takes S Bl Ab Rf Ur Rq Rd) (backUp : Ur → Ab → Prop)
    (Inv : S → List (Ev Bl Ab Rq Ur Rd Rf Q A) → Prop) : Prop where
  refused : ∀ {s h s'} (now : U64) (b : Bl) (x : Ab) (why : Ur),
    Inv s h → m.arrive s now b = ok (.Up x, s') → backUp why x →
    ∃ s'', m.refused s' now why = ok s'' ∧
      Inv s'' (h ++ [.below b, .up (.record x), .above (.refusal why)])

variable {E B U W D : Type} {m : layer.Takes S Bl Ab Rf Ur Rq Rd} {api : Api S Q A}
  {r : Rfc E B U W D} {rd : Reading B U W D Bl (Told Ab A) (Asked Rq Ur Q) (Item Rd Rf)}
  {bound : Nat} {back : Rf → Bl → Prop} {backUp : Ur → Ab → Prop}
  {Rel : S → List E → List (Ev Bl Ab Rq Ur Rd Rf Q A) → Prop}

/-- A layer that meets its RFC spec is lawful on the states related to
some log. -/
theorem MeetsRfc.lawful (hm : MeetsRfc m api r rd bound back backUp Rel) :
    Lawful m api bound back (fun s h => ∃ l, Rel s l h) where
  arrive := by
    rintro s h now b ⟨l, rel⟩
    obtain ⟨a, s', e, hb, k⟩ := hm.arrive now b rel
    refine ⟨a, s', e, hb, ?_⟩
    rcases k with ⟨es, r', -⟩ | ⟨da, -, es, r', -⟩
    · exact Or.inl ⟨_, r'⟩
    · exact Or.inr ⟨da, _, r'⟩
  call := by
    rintro s h now q ⟨l, rel⟩
    obtain ⟨x, s', es, e, r', -⟩ := hm.call now q rel
    exact ⟨x, s', e, _, r'⟩
  header := by
    rintro s h rq ⟨l, rel⟩
    obtain ⟨o, e, k, -⟩ := hm.header rq rel
    refine ⟨o, e, fun hd ho => ?_⟩
    obtain ⟨bd, bl, k⟩ := k hd ho
    refine ⟨bd, bl, fun now out hl => ?_⟩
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
theorem MeetsRfc.answers (hm : MeetsRfc m api r rd bound back backUp Rel) :
    Answers m backUp (fun s h => ∃ l, Rel s l h) where
  refused := by
    rintro s h s' now b x why ⟨l, rel⟩ ea hb
    obtain ⟨a, s₁, e, -, k⟩ := hm.arrive now b rel
    rw [ea] at e
    simp only [ok.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    rcases k with ⟨es, -, -, -, k⟩ | ⟨c, -⟩
    · obtain ⟨s'', es', er, r'', -⟩ := k x rfl why hb
      exact ⟨s'', er, _, by simpa [answer] using r''⟩
    · cases c

end Contract

/-! ## Facts about the translated slices and lengths -/

section Facts

theorem spec_ok {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

theorem usize_add {x y : Usize} (h : x.val + y.val ≤ Usize.max) :
    ∃ z, x + y = ok z ∧ z.val = x.val + y.val :=
  spec_ok (Usize.add_spec h)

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

theorem index_range_mut (out : Slice U8) (a b : Usize) (h : a.val ≤ b.val ∧ b.val ≤ out.length) :
    ∃ (sub : Slice U8) (back : Slice U8 → Slice U8),
      core.slice.index.SliceIndexRangeUsizeSlice.index_mut { start := a, «end» := b } out =
        ok (sub, back) ∧ sub.val = out.val.slice a.val b.val ∧
      ∀ s2 : Slice U8, (back s2).val = out.val.setSlice! a.val s2.val := by
  unfold core.slice.index.SliceIndexRangeUsizeSlice.index_mut
  split_ifs with c
  · exact ⟨_, _, rfl, by simp, fun s2 => by simp⟩
  · exact absurd ⟨by scalar_tac, by scalar_tac⟩ c

theorem index_to_mut (out : Slice U8) (b : Usize) (h : b.val ≤ out.length) :
    ∃ (sub : Slice U8) (back : Slice U8 → Slice U8),
      core.slice.index.SliceIndexRangeToUsizeSlice.index_mut { «end» := b } out =
        ok (sub, back) ∧ sub.val = out.val.slice 0 b.val ∧
      ∀ s2 : Slice U8, (back s2).val = out.val.setSlice! 0 s2.val := by
  unfold core.slice.index.SliceIndexRangeToUsizeSlice.index_mut
  split_ifs with c
  · exact ⟨_, _, rfl, by simp, fun s2 => by simp⟩
  · exact absurd (by scalar_tac) c

theorem fill_zero (s : Slice U8) : ∃ z : Slice U8,
    core.slice.Slice.fill core.clone.CloneU8 s 0#u8 = ok z ∧ z.val = List.replicate s.length 0#u8 := by
  obtain ⟨z, e, -, hz⟩ := spec_ok (core.slice.Slice.fill.spec core.clone.CloneU8 s 0#u8
    (by simp [liftFun1]))
  exact ⟨z, e, hz⟩

theorem setSlice_eq {α : Type} {l s : List α} {n : Nat} (h : n + s.length ≤ l.length) :
    l.setSlice! n s = l.take n ++ s ++ l.drop (n + s.length) := by
  unfold List.setSlice!
  have hk : min s.length (l.length - n) = s.length := by omega
  simp only [hk, List.take_of_length_le (le_refl _)]

theorem pad_eq_of {a b : Nat} {o : List U8} (h : a = b ∨ (b ≤ a ∧ a ≤ o.length)) :
    pad a o = pad b o := by
  rcases h with rfl | ⟨h₁, h₂⟩
  · rfl
  · rw [pad_of_le h₂, pad_of_le (by omega)]

end Facts

/-! ## A chain -/

section Chain

-- One `simp` set closes the several goals of each case; not every lemma is
-- used in each.
set_option linter.unusedSimpArgs false

variable {L U Bl Ab Ab' Rq Rq' Rd Rf Ur Ur' Q A Q' A' : Type}

/-- The translated `Chain` of a lower and an upper layer, as a layer: the
upper layer's `Layer` is its own. -/
abbrev chainT (up : layer.Takes U Ab Ab' Ur Ur' Rq' Rq) (lo : layer.Takes L Bl Ab Rf Ur Rq Rd) :
    layer.Takes (layer.Chain L U Bl Ab Rf Ur Rq Rd Ab' Ur' Rq' Rq Rq') Bl Ab' Rf Ur' Rq' Rd :=
  layer.Chain.Insts.Fictionet_coreLayerTakes up up.LayerInst lo

/-- A chain's API is its upper layer's: a call goes to the upper layer. -/
def chainApi (api : Api U Q' A') :
    Api (layer.Chain L U Bl Ab Rf Ur Rq Rd Ab' Ur' Rq' Rq Rq') Q' A' where
  call s now q := do
    let (x, u) ← api.call s.upper now q
    ok (x, { s with upper := u })

/-- Two parts joined by calls: the records the lower layer handed up are
what was offered to the upper layer from below, taken or not, and what the
lower layer took from above is what the upper layer handed down, refusals
included. -/
structure Linked (h₁ : List (Ev Bl Ab Rq Ur Rd Rf Q A))
    (h₂ : List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A')) : Prop where
  up : ups h₁ = (arrivals h₂).map Told.record
  down : aboves h₁ = (downs h₂).map Item.asked

/-- A chain's state: each part keeps its own invariant, the two are linked,
and what crossed the chain's sides is what crossed the lower layer's below
and down sides and the upper layer's up and above sides. -/
abbrev ChainInv (I₁ : L → List (Ev Bl Ab Rq Ur Rd Rf Q A) → Prop)
    (I₂ : U → List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A') → Prop)
    (s : layer.Chain L U Bl Ab Rf Ur Rq Rd Ab' Ur' Rq' Rq Rq')
    (H : List (Ev Bl Ab' Rq' Ur' Rd Rf Q' A')) : Prop :=
  ∃ h₁ h₂, I₁ s.lower h₁ ∧ I₂ s.upper h₂ ∧ Linked h₁ h₂ ∧
    belows H = belows h₁ ∧ arrivals H = arrivals h₁ ∧ downs H = downs h₁ ∧
    ups H = ups h₂ ∧ aboves H = aboves h₂

variable {lo : layer.Takes L Bl Ab Rf Ur Rq Rd} {up : layer.Takes U Ab Ab' Ur Ur' Rq' Rq}
  {api₁ : Api L Q A} {api₂ : Api U Q' A'} {b₁ b₂ : Nat} {back : Rf → Bl → Prop}
  {backM : Ur → Ab → Prop}
  {I₁ : L → List (Ev Bl Ab Rq Ur Rd Rf Q A) → Prop}
  {I₂ : U → List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A') → Prop}

theorem chain_arrive (hl : Lawful lo api₁ b₁ back I₁) (ha : Answers lo backM I₁)
    (hu : Lawful up api₂ b₂ backM I₂)
    {s : layer.Chain L U Bl Ab Rf Ur Rq Rd Ab' Ur' Rq' Rq Rq'}
    {H : List (Ev Bl Ab' Rq' Ur' Rd Rf Q' A')} (now : U64) (b : Bl) (inv : ChainInv I₁ I₂ s H) :
    ∃ a s', (chainT up lo).arrive s now b = ok (a, s') ∧ Hands back b a ∧
      (ChainInv I₁ I₂ s' (H ++ .below b :: answer a) ∨
        (a = .Done ∧ ChainInv I₁ I₂ s' (H ++ [.offered b]))) := by
  obtain ⟨h₁, h₂, i₁, i₂, lk, eb, ev, ed, eu, ea⟩ := inv
  obtain ⟨a₁, s₁, e₁, hb₁, j₁⟩ := hl.arrive now b i₁
  rcases j₁ with j₁ | ⟨rfl, j₁⟩
  · cases a₁ with
    | Done =>
      refine ⟨.Done, { s with lower := s₁ }, ?_, trivial, Or.inl ⟨_, h₂, j₁, i₂,
        ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩⟩
      · simp [layer.Chain.Insts.Fictionet_coreLayerTakes.arrive, layer.arrive_through, e₁]
      all_goals simp [answer, lk.up, lk.down, eb, ev, ed, eu, ea]
    | Refused f =>
      refine ⟨.Refused f, { s with lower := s₁ }, ?_, hb₁, Or.inl ⟨_, h₂, j₁, i₂,
        ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩⟩
      · simp [layer.Chain.Insts.Fictionet_coreLayerTakes.arrive, layer.arrive_through, e₁]
      all_goals simp [answer, lk.up, lk.down, eb, ev, ed, eu, ea]
    | Up x =>
      obtain ⟨a₂, s₂, e₂, hb₂, j₂⟩ := hu.arrive now x i₂
      rcases j₂ with j₂ | ⟨rfl, j₂⟩
      · cases a₂ with
        | Done =>
          refine ⟨.Done, { s with lower := s₁, upper := s₂ }, ?_, trivial, Or.inl ⟨_, _, j₁, j₂,
            ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩⟩
          · simp [layer.Chain.Insts.Fictionet_coreLayerTakes.arrive, layer.arrive_through, e₁, e₂]
          all_goals simp [answer, lk.up, lk.down, eb, ev, ed, eu, ea]
        | Refused why =>
          obtain ⟨s₃, e₃, j₃⟩ := ha.refused now b x why i₁ e₁ hb₂
          refine ⟨.Done, { s with lower := s₃, upper := s₂ }, ?_, trivial, Or.inl ⟨_, _, j₃, j₂,
            ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩⟩
          · simp [layer.Chain.Insts.Fictionet_coreLayerTakes.arrive, layer.arrive_through, e₁, e₂,
              e₃]
          all_goals simp [answer, Item.asked, lk.up, lk.down, eb, ev, ed, eu, ea]
        | Up y =>
          refine ⟨.Up y, { s with lower := s₁, upper := s₂ }, ?_, trivial, Or.inl ⟨_, _, j₁, j₂,
            ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩⟩
          · simp [layer.Chain.Insts.Fictionet_coreLayerTakes.arrive, layer.arrive_through, e₁, e₂]
          all_goals simp [answer, lk.up, lk.down, eb, ev, ed, eu, ea]
      · refine ⟨.Done, { s with lower := s₁, upper := s₂ }, ?_, trivial, Or.inl ⟨_, _, j₁, j₂,
          ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩⟩
        · simp [layer.Chain.Insts.Fictionet_coreLayerTakes.arrive, layer.arrive_through, e₁, e₂]
        all_goals simp [answer, lk.up, lk.down, eb, ev, ed, eu, ea]
  · refine ⟨.Done, { s with lower := s₁ }, ?_, trivial, Or.inr ⟨rfl, _, h₂, j₁, i₂,
      ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩⟩
    · simp [layer.Chain.Insts.Fictionet_coreLayerTakes.arrive, layer.arrive_through, e₁]
    all_goals simp [lk.up, lk.down, eb, ev, ed, eu, ea]

theorem chain_call (hu : Lawful up api₂ b₂ backM I₂)
    {s : layer.Chain L U Bl Ab Rf Ur Rq Rd Ab' Ur' Rq' Rq Rq'}
    {H : List (Ev Bl Ab' Rq' Ur' Rd Rf Q' A')} (now : U64) (q : Q') (inv : ChainInv I₁ I₂ s H) :
    ∃ x s', (chainApi (L := L) (Bl := Bl) (Rf := Rf) (Rd := Rd) api₂).call s now q = ok (x, s') ∧
      ChainInv I₁ I₂ s' (H ++ [.above (.call q), .up (.answer x)]) := by
  obtain ⟨h₁, h₂, i₁, i₂, lk, eb, ev, ed, eu, ea⟩ := inv
  obtain ⟨x, s₂, e₂, j₂⟩ := hu.call now q i₂
  refine ⟨x, { s with upper := s₂ }, ?_, h₁, _, i₁, j₂, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · simp [chainApi, e₂]
  all_goals simp [lk.up, lk.down, eb, ev, ed, eu, ea]

theorem chain_header (hl : Lawful lo api₁ b₁ back I₁) (hu : Lawful up api₂ b₂ backM I₂)
    (hpu : PadsNothing up (fun t => ∃ h, I₂ t h))
    (hb : b₁ + b₂ ≤ Usize.max) {s : layer.Chain L U Bl Ab Rf Ur Rq Rd Ab' Ur' Rq' Rq Rq'}
    {H : List (Ev Bl Ab' Rq' Ur' Rd Rf Q' A')} (rq : Rq') (inv : ChainInv I₁ I₂ s H) :
    ∃ o, (chainT up lo).LayerInst.header s rq = ok o ∧
      ∀ hd, o = some hd → hd.len.val ≤ b₁ + b₂ ∧ hd.least.val ≤ b₁ + b₂ ∧
        ∀ (now : U64) (out : Slice U8), hd.len.val ≤ out.length →
          ∃ s' out', (chainT up lo).LayerInst.wrap s now rq out = ok (s', out') ∧
            out'.length = out.length ∧
            out'.val.drop hd.len.val = out.val.drop hd.len.val ∧
            ChainInv I₁ I₂ s' (H ++ [.above (.unit rq (out.val.drop hd.len.val)),
              .down (.unit hd.requested (pad hd.least.val out'.val))]) := by
  obtain ⟨h₁, h₂, i₁, i₂, lk, eb, ev, ed, eu, ea⟩ := inv
  obtain ⟨o₂, eh₂, k₂⟩ := hu.header rq i₂
  cases o₂ with
  | none =>
    refine ⟨none, ?_, fun hd h => by cases h⟩
    simp [layer.Chain.Insts.Fictionet_coreLayerLayer.header, layer.header_through, eh₂]
  | some inner =>
    obtain ⟨bi, -, k₂⟩ := k₂ inner rfl
    have pi : inner.least.val ≤ inner.len.val := hpu _ _ _ ⟨h₂, i₂⟩ eh₂
    obtain ⟨o₁, eh₁, k₁⟩ := hl.header inner.requested i₁
    cases o₁ with
    | none =>
      refine ⟨none, ?_, fun hd h => by cases h⟩
      simp [layer.Chain.Insts.Fictionet_coreLayerLayer.header, layer.header_through, eh₂, eh₁]
    | some outer =>
      obtain ⟨bo, bol, k₁⟩ := k₁ outer rfl
      obtain ⟨il, eil, hil⟩ := usize_add (x := outer.len) (y := inner.least) (by omega)
      obtain ⟨len, el, hlen⟩ := usize_add (x := outer.len) (y := inner.len) (by omega)
      -- The chain's header, either way the least length goes.
      have main : ∀ hdC : layer.Header Rd,
          (chainT up lo).LayerInst.header s rq = ok (some hdC) → hdC.len = len →
          hdC.requested = outer.requested →
          (hdC.least = outer.least ∨
            (outer.least.val ≤ hdC.least.val ∧ hdC.least.val ≤ outer.len.val + inner.len.val)) →
          ∃ o, (chainT up lo).LayerInst.header s rq = ok o ∧
            ∀ hd, o = some hd → hd.len.val ≤ b₁ + b₂ ∧ hd.least.val ≤ b₁ + b₂ ∧
              ∀ (now : U64) (out : Slice U8), hd.len.val ≤ out.length →
                ∃ s' out', (chainT up lo).LayerInst.wrap s now rq out = ok (s', out') ∧
                  out'.length = out.length ∧
                  out'.val.drop hd.len.val = out.val.drop hd.len.val ∧
                  ChainInv I₁ I₂ s' (H ++ [.above (.unit rq (out.val.drop hd.len.val)),
                    .down (.unit hd.requested (pad hd.least.val out'.val))]) := by
        intro hdC ehC hlC hrC hleC
        refine ⟨some hdC, ehC, ?_⟩
        rintro hd ⟨⟩
        have hlb : hdC.least.val ≤ b₁ + b₂ := by
          rcases hleC with e | ⟨-, e⟩
          · rw [e]; omega
          · omega
        refine ⟨by rw [hlC]; omega, hlb, fun now out hout => ?_⟩
        rw [hlC] at hout ⊢
        simp only [Slice.length] at hout
        have hol : outer.len.val ≤ out.length := by simp only [Slice.length]; omega
        obtain ⟨back', eix, hback⟩ := index_from out outer.len hol
        obtain ⟨s₂, s1, ew₂, l2, d2, j₂⟩ := k₂ now (out.drop outer.len)
          (by simp only [Slice.length, Slice.getElem!_val_drop, List.length_drop]; omega)
        have hl1 : (back' s1).length = out.length := by
          simp only [Slice.length, hback, List.length_setSlice!]
        obtain ⟨s₁, out2, ew₁, l1, d1, j₁⟩ := k₁ now (back' s1) (by rw [hl1]; exact hol)
        have hs1 : s1.val.length = out.val.length - outer.len.val := by
          have := l2; simp only [Slice.length, Slice.getElem!_val_drop, List.length_drop] at this
          exact this
        have hd1 : (back' s1).val.drop outer.len.val = s1.val := by
          rw [hback]; exact setSlice_drop _ _ _ hs1 hol
        have hunit : out.val.drop (outer.len.val + inner.len.val) = s1.val.drop inner.len.val := by
          rw [d2]; simp [List.drop_drop]
        have hp1 : pad inner.least.val s1.val = s1.val := pad_of_le (by omega)
        have hl2 : out2.val.length = out.val.length := by
          have := l1; rw [hl1] at this; simpa [Slice.length] using this
        have hp2 : pad hdC.least.val out2.val = pad outer.least.val out2.val := by
          rcases hleC with e | ⟨e₁, e₂⟩
          · rw [e]
          · exact pad_eq_of (Or.inr ⟨e₁, by omega⟩)
        refine ⟨{ s with lower := s₁, upper := s₂ }, out2, ?_, ?_, ?_, _, _, j₁, j₂, ⟨?_, ?_⟩,
          ?_, ?_, ?_, ?_, ?_⟩
        · simp [layer.Chain.Insts.Fictionet_coreLayerLayer.wrap, layer.wrap_through, eh₂, eh₁, eix,
            ew₂, ew₁]
        · rw [l1, hl1]
        · simp only [hlen]
          rw [← List.drop_drop, d1, hd1, ← hunit]
        all_goals simp [Item.asked, lk.up, lk.down, eb, ev, ed, eu, ea, hd1, hlen, hunit, hp1,
          hp2, hrC]
      by_cases c : outer.least.val < il.val
      · refine main { outer with len := len, least := il } ?_ rfl rfl
          (Or.inr ⟨by simp only; omega, by simp only; omega⟩)
        simp [layer.Chain.Insts.Fictionet_coreLayerLayer.header, layer.header_through, eh₂, eh₁,
          eil, el, c]
      · refine main { outer with len := len } ?_ rfl rfl (Or.inl rfl)
        simp [layer.Chain.Insts.Fictionet_coreLayerLayer.header, layer.header_through, eh₂, eh₁,
          eil, el, c]

theorem chain_want (hl : Lawful lo api₁ b₁ back I₁) (hu : Lawful up api₂ b₂ backM I₂)
    {s : layer.Chain L U Bl Ab Rf Ur Rq Rd Ab' Ur' Rq' Rq Rq'}
    {H : List (Ev Bl Ab' Rq' Ur' Rd Rf Q' A')} (now : U64) (rq : Rq') (inv : ChainInv I₁ I₂ s H) :
    ∃ s', (chainT up lo).LayerInst.want s now rq = ok s' ∧ ChainInv I₁ I₂ s' H := by
  obtain ⟨h₁, h₂, i₁, i₂, lk, eb, ev, ed, eu, ea⟩ := inv
  obtain ⟨o₂, eh₂, -⟩ := hu.header rq i₂
  cases o₂ with
  | none =>
    obtain ⟨s₂, ew, j₂⟩ := hu.want now rq i₂
    exact ⟨{ s with upper := s₂ }, by
      simp [layer.Chain.Insts.Fictionet_coreLayerLayer.want, eh₂, ew], h₁, h₂, i₁, j₂, lk, eb, ev,
      ed, eu, ea⟩
  | some inner =>
    obtain ⟨s₁, ew, j₁⟩ := hl.want now inner.requested i₁
    exact ⟨{ s with lower := s₁ }, by
      simp [layer.Chain.Insts.Fictionet_coreLayerLayer.want, eh₂, ew], h₁, h₂, j₁, i₂, lk, eb, ev,
      ed, eu, ea⟩

theorem chain_wake (hl : Lawful lo api₁ b₁ back I₁) (hu : Lawful up api₂ b₂ backM I₂)
    {s : layer.Chain L U Bl Ab Rf Ur Rq Rd Ab' Ur' Rq' Rq Rq'}
    {H : List (Ev Bl Ab' Rq' Ur' Rd Rf Q' A')} (inv : ChainInv I₁ I₂ s H) :
    ∃ w, (chainT up lo).LayerInst.wake s = ok w := by
  obtain ⟨h₁, h₂, i₁, i₂, -⟩ := inv
  obtain ⟨w₁, e₁⟩ := hl.wake i₁
  obtain ⟨w₂, e₂⟩ := hu.wake i₂
  by_cases c : w₁.val < w₂.val
  · exact ⟨w₁, by simp [layer.Chain.Insts.Fictionet_coreLayerLayer.wake, e₁, e₂, c]⟩
  · exact ⟨w₂, by simp [layer.Chain.Insts.Fictionet_coreLayerLayer.wake, e₁, e₂, c]⟩

theorem chain_prepare (hl : Lawful lo api₁ b₁ back I₁) (hu : Lawful up api₂ b₂ backM I₂)
    (hb : b₁ + b₂ ≤ Usize.max) {s : layer.Chain L U Bl Ab Rf Ur Rq Rd Ab' Ur' Rq' Rq Rq'}
    {H : List (Ev Bl Ab' Rq' Ur' Rd Rf Q' A')} (now : U64) (inv : ChainInv I₁ I₂ s H) :
    ∃ o s', (chainT up lo).LayerInst.prepare s now = ok (o, s') ∧
      ChainInv I₁ I₂ s' H ∧
      ∀ hd, o = some hd → hd.len.val ≤ b₁ + b₂ ∧ ∀ out : Slice U8, out.length = hd.len.val →
        ∃ s'' out', (chainT up lo).LayerInst.emit s' now out = ok (s'', out') ∧
          out'.length = hd.len.val ∧
          ChainInv I₁ I₂ s'' (H ++ [.down (.unit hd.requested out'.val)]) := by
  obtain ⟨h₁, h₂, i₁, i₂, lk, eb, ev, ed, eu, ea⟩ := inv
  obtain ⟨o₁, s₁, ep₁, j₁, k₁⟩ := hl.prepare now i₁
  cases o₁ with
  | some hd₁ =>
    refine ⟨some hd₁, { s with lower := s₁, pending := .Lower }, ?_,
      ⟨h₁, h₂, j₁, i₂, lk, eb, ev, ed, eu, ea⟩, ?_⟩
    · simp [layer.Chain.Insts.Fictionet_coreLayerLayer.prepare, layer.prepare_through, ep₁]
    · rintro hd ⟨⟩
      obtain ⟨bd, k₁⟩ := k₁ hd₁ rfl
      refine ⟨by omega, fun out hl' => ?_⟩
      obtain ⟨s₁', out', ee, l', j₁'⟩ := k₁ out hl'
      refine ⟨{ s with lower := s₁', pending := .Nothing }, out', ?_, l', _, h₂, j₁', i₂,
        ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
      · simp [layer.Chain.Insts.Fictionet_coreLayerLayer.emit, layer.emit_through, ee]
      all_goals simp [lk.up, lk.down, eb, ev, ed, eu, ea]
  | none =>
    obtain ⟨o₂, s₂, ep₂, j₂, k₂⟩ := hu.prepare now i₂
    cases o₂ with
    | none =>
      refine ⟨none, { s with lower := s₁, upper := s₂, pending := .Nothing }, ?_,
        ⟨h₁, h₂, j₁, j₂, lk, eb, ev, ed, eu, ea⟩, fun hd h => by cases h⟩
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
          refine ⟨none, { s with lower := s₄, upper := s₂, pending := .Nothing }, ?_,
            ⟨h₁, h₂, j₄, j₂, lk, eb, ev, ed, eu, ea⟩, fun hd h => by cases h⟩
          simp [layer.Chain.Insts.Fictionet_coreLayerLayer.prepare, layer.prepare_through,
            layer.prepare_lower, ep₁, ep₂, eh, ew, ep₄]
        | some hd₄ =>
          refine ⟨some hd₄, { s with lower := s₄, upper := s₂, pending := .Lower }, ?_,
            ⟨h₁, h₂, j₄, j₂, lk, eb, ev, ed, eu, ea⟩, ?_⟩
          · simp [layer.Chain.Insts.Fictionet_coreLayerLayer.prepare, layer.prepare_through,
              layer.prepare_lower, ep₁, ep₂, eh, ew, ep₄]
          · rintro hd ⟨⟩
            obtain ⟨bd, k₄⟩ := k₄ hd₄ rfl
            refine ⟨by omega, fun out hl' => ?_⟩
            obtain ⟨s₄', out', ee, l', j₄'⟩ := k₄ out hl'
            refine ⟨{ s with lower := s₄', upper := s₂, pending := .Nothing }, out', ?_, l', _,
              h₂, j₄', j₂, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
            · simp [layer.Chain.Insts.Fictionet_coreLayerLayer.emit, layer.emit_through, ee]
            all_goals simp [lk.up, lk.down, eb, ev, ed, eu, ea]
      | some outer =>
        obtain ⟨bo, bol, kw⟩ := kh outer rfl
        obtain ⟨en, een, hen⟩ := usize_add (x := outer.len) (y := unit.len) (by omega)
        -- The chain's output, of the length its `prepare` answers either way.
        have emitOk : ∀ L' : Usize, L'.val = max en.val outer.least.val →
            ∀ out : Slice U8, out.length = L'.val →
            ∃ s'' out', (chainT up lo).LayerInst.emit
                { s with lower := s₁, upper := s₂, pending := .Upper outer.len unit.requested en }
                now out = ok (s'', out') ∧ out'.length = L'.val ∧
              ChainInv I₁ I₂ s'' (H ++ [.down (.unit outer.requested out'.val)]) := by
          intro L' hL out hout
          simp only [Slice.length] at hout
          have hend : en.val ≤ out.val.length := by omega
          obtain ⟨sub, back1, ei1, hsub, hb1⟩ := index_range_mut out outer.len en
            ⟨by omega, by simp only [Slice.length]; omega⟩
          have hsubl : sub.length = unit.len.val := by
            simp only [Slice.length, hsub, List.slice_length]; omega
          obtain ⟨s₂', s1, ee₂, l2, j₂'⟩ := k₂ sub hsubl
          have hs1 : s1.val.length = unit.len.val := by simpa [Slice.length] using l2
          have hout1 : (back1 s1).val = out.val.take outer.len.val ++ s1.val ++
              out.val.drop en.val := by
            rw [hb1, setSlice_eq (by omega), hs1, hen]
          have hl1 : (back1 s1).val.length = out.val.length := by
            rw [hb1, List.length_setSlice!]
          obtain ⟨sub2, back2, ei2, hsub2, hb2⟩ := index_to_mut (back1 s1) en
            (by simp only [Slice.length]; omega)
          have htake : (out.val.take outer.len.val).length = outer.len.val := by
            simp; omega
          have hsub2v : sub2.val = out.val.take outer.len.val ++ s1.val := by
            rw [hsub2, hout1, List.slice_zero_j, List.take_left' (by simp [htake, hs1, hen])]
          have hsub2l : outer.len.val ≤ sub2.length := by
            simp only [Slice.length, hsub2v, List.length_append, htake]; omega
          obtain ⟨s₁', s3, ew₁, l3, d3, j₁'⟩ := kw now sub2 hsub2l
          have hs3 : s3.val.length = en.val := by
            have := l3; simp only [Slice.length, hsub2v, List.length_append, htake, hs1] at this
            omega
          have hdrop : sub2.val.drop outer.len.val = s1.val := by
            rw [hsub2v, List.drop_left' htake]
          have hout2 : (back2 s3).val = s3.val ++ (back1 s1).val.drop en.val := by
            rw [hb2, setSlice_eq (by omega)]
            simp [hs3]
          have hl2 : (back2 s3).val.length = out.val.length := by
            rw [hb2, List.length_setSlice!, hl1]
          by_cases cf : en.val < out.val.length
          · obtain ⟨back3, ei3, hb3⟩ := index_from (back2 s3) en
              (by simp only [Slice.length]; omega)
            obtain ⟨z, ez, hz⟩ := fill_zero ((back2 s3).drop en)
            have hL : out.val.length = outer.least.val := by omega
            have hzl : z.val = List.replicate (outer.least.val - en.val) 0#u8 := by
              rw [hz]; congr 1
              simp only [Slice.length, Slice.getElem!_val_drop, List.length_drop, hl2]; omega
            have hfin : (back3 z).val = pad outer.least.val s3.val := by
              rw [hb3, setSlice_eq (by rw [hzl]; simp; omega), hzl, hout2, List.take_left' hs3,
                List.drop_of_length_le (by simp [List.length_drop, hl1, hs3]; omega)]
              simp [pad, hs3]
            refine ⟨{ s with lower := s₁', upper := s₂', pending := .Nothing }, back3 z, ?_, ?_,
              _, _, j₁', j₂', ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
            · simp [layer.Chain.Insts.Fictionet_coreLayerLayer.emit, layer.emit_through, ei1, ee₂,
                ei2, ew₁, Slice.len_val, Slice.length, hl2, cf, ei3, ez]
            · simp only [Slice.length]; rw [hfin]; simp [pad, hs3]; omega
            all_goals simp [Item.asked, lk.up, lk.down, eb, ev, ed, eu, ea, hdrop, hfin]
          · have hL : out.val.length = en.val := by omega
            have hfin : (back2 s3).val = pad outer.least.val s3.val := by
              rw [pad_of_le (by omega), hout2, List.drop_of_length_le (by omega)]
              simp
            refine ⟨{ s with lower := s₁', upper := s₂', pending := .Nothing }, back2 s3, ?_, ?_,
              _, _, j₁', j₂', ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
            · simp [layer.Chain.Insts.Fictionet_coreLayerLayer.emit, layer.emit_through, ei1, ee₂,
                ei2, ew₁, Slice.len_val, Slice.length, hl2, hL]
            · simp only [Slice.length]; omega
            all_goals simp [Item.asked, lk.up, lk.down, eb, ev, ed, eu, ea, hdrop, hfin]
        by_cases c : en.val < outer.least.val
        · refine ⟨some { outer with len := outer.least, least := 0#usize },
            { s with lower := s₁, upper := s₂, pending := .Upper outer.len unit.requested en }, ?_,
            ⟨h₁, h₂, j₁, j₂, lk, eb, ev, ed, eu, ea⟩, ?_⟩
          · simp [layer.Chain.Insts.Fictionet_coreLayerLayer.prepare, layer.prepare_through, ep₁,
              ep₂, eh, een, c]
          rintro hd ⟨⟩
          exact ⟨by simp only; omega, emitOk _ (by simp only; omega)⟩
        · refine ⟨some { outer with len := en, least := 0#usize },
            { s with lower := s₁, upper := s₂, pending := .Upper outer.len unit.requested en }, ?_,
            ⟨h₁, h₂, j₁, j₂, lk, eb, ev, ed, eu, ea⟩, ?_⟩
          · simp [layer.Chain.Insts.Fictionet_coreLayerLayer.prepare, layer.prepare_through, ep₁,
              ep₂, eh, een, c]
          rintro hd ⟨⟩
          exact ⟨by simp only; omega, emitOk _ (by simp only; omega)⟩

/-- A chain is lawful, its parts linked, when its lower layer is lawful and
takes refusals of what it hands up, its upper layer is lawful and refuses
only with refusals that hold the record it was given, as the lower layer
reads them, and their lengths add up inside a `usize`. -/
theorem chain_lawful (hl : Lawful lo api₁ b₁ back I₁) (ha : Answers lo backM I₁)
    (hu : Lawful up api₂ b₂ backM I₂) (hpu : PadsNothing up (fun t => ∃ h, I₂ t h))
    (hb : b₁ + b₂ ≤ Usize.max) :
    Lawful (chainT up lo) (chainApi (L := L) (Bl := Bl) (Rf := Rf) (Rd := Rd) api₂) (b₁ + b₂)
      back (ChainInv I₁ I₂) where
  arrive now b inv := chain_arrive hl ha hu now b inv
  call now q inv := chain_call hu now q inv
  header rq inv := chain_header hl hu hpu hb rq inv
  want now rq inv := chain_want hl hu now rq inv
  prepare now inv := chain_prepare hl hu hb now inv
  wake inv := chain_wake hl hu inv

/-- A chain takes a refusal of what it handed up when its upper layer does:
`Chain::refused` gives it to the upper layer, which handed the record up.
So a chain is a lower layer like any other, and chains nest on either
side. -/
theorem chain_answers {backU : Ur' → Ab' → Prop} (hl : Lawful lo api₁ b₁ back I₁)
    (ha : Answers lo backM I₁) (hu : Lawful up api₂ b₂ backM I₂) (hau : Answers up backU I₂) :
    Answers (chainT up lo) backU (ChainInv I₁ I₂) where
  refused := by
    intro s H s' now b y why inv ea hb
    obtain ⟨h₁, h₂, i₁, i₂, lk, eb, ev, ed, eu, ea'⟩ := inv
    obtain ⟨a₁, s₁, e₁, hb₁, j₁⟩ := hl.arrive now b i₁
    rcases j₁ with j₁ | ⟨rfl, j₁⟩
    · cases a₁ with
      | Done =>
        simp [layer.Chain.Insts.Fictionet_coreLayerTakes.arrive, layer.arrive_through, e₁] at ea
      | Refused f =>
        simp [layer.Chain.Insts.Fictionet_coreLayerTakes.arrive, layer.arrive_through, e₁] at ea
      | Up x =>
        obtain ⟨a₂, s₂, e₂, hb₂, j₂⟩ := hu.arrive now x i₂
        rcases j₂ with j₂ | ⟨rfl, j₂⟩
        · cases a₂ with
          | Done =>
            simp [layer.Chain.Insts.Fictionet_coreLayerTakes.arrive, layer.arrive_through, e₁,
              e₂] at ea
          | Refused w =>
            obtain ⟨s₃, e₃, -⟩ := ha.refused now b x w i₁ e₁ hb₂
            simp [layer.Chain.Insts.Fictionet_coreLayerTakes.arrive, layer.arrive_through, e₁,
              e₂, e₃] at ea
          | Up y' =>
            simp [layer.Chain.Insts.Fictionet_coreLayerTakes.arrive, layer.arrive_through, e₁,
              e₂] at ea
            obtain ⟨rfl, rfl⟩ := ea
            obtain ⟨s₃, er, j₃⟩ := hau.refused now x y' why i₂ e₂ hb
            refine ⟨{ s with lower := s₁, upper := s₃ }, ?_, _, _, j₁, j₃,
              ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
            · simp [layer.Chain.Insts.Fictionet_coreLayerTakes.refused, er]
            all_goals simp [answer, lk.up, lk.down, eb, ev, ed, eu, ea']
        · simp [layer.Chain.Insts.Fictionet_coreLayerTakes.arrive, layer.arrive_through, e₁,
            e₂] at ea
    · simp [layer.Chain.Insts.Fictionet_coreLayerTakes.arrive, layer.arrive_through, e₁] at ea

/-- A chain pads nothing behind its header when neither of its layers
does: its least length is its lower layer's, or its upper layer's behind
the lower header, and neither passes the header. -/
theorem chain_padsNothing (hl : Lawful lo api₁ b₁ back I₁) (hu : Lawful up api₂ b₂ backM I₂)
    (hb : b₁ + b₂ ≤ Usize.max) (hpl : PadsNothing lo (fun t => ∃ h, I₁ t h))
    (hpu : PadsNothing up (fun t => ∃ h, I₂ t h)) :
    PadsNothing (chainT up lo) (fun t => ∃ H, ChainInv I₁ I₂ t H) := by
  rintro s rq hd ⟨H, h₁, h₂, i₁, i₂, -⟩ e
  obtain ⟨o₂, eh₂, k₂⟩ := hu.header rq i₂
  cases o₂ with
  | none =>
    simp [layer.Chain.Insts.Fictionet_coreLayerLayer.header, layer.header_through, eh₂] at e
  | some inner =>
    have pi := hpu _ _ _ ⟨h₂, i₂⟩ eh₂
    obtain ⟨bi, -, -⟩ := k₂ inner rfl
    obtain ⟨o₁, eh₁, k₁⟩ := hl.header inner.requested i₁
    cases o₁ with
    | none =>
      simp [layer.Chain.Insts.Fictionet_coreLayerLayer.header, layer.header_through, eh₂,
        eh₁] at e
    | some outer =>
      have po := hpl _ _ _ ⟨h₁, i₁⟩ eh₁
      obtain ⟨bo, -, -⟩ := k₁ outer rfl
      obtain ⟨il, eil, hil⟩ := usize_add (x := outer.len) (y := inner.least) (by omega)
      obtain ⟨len, el, hlen⟩ := usize_add (x := outer.len) (y := inner.len) (by omega)
      by_cases c : outer.least.val < il.val
      · simp [layer.Chain.Insts.Fictionet_coreLayerLayer.header, layer.header_through, eh₂, eh₁,
          eil, el, c] at e
        subst e
        simp only; omega
      · simp [layer.Chain.Insts.Fictionet_coreLayerLayer.header, layer.header_through, eh₂, eh₁,
          eil, el, c] at e
        subst e
        simp only; omega

end Chain

/-! ## A pair -/

section Lift

variable {Bl Ab Ab' Rq Rq' Ur Ur' Rd Rf Rf' Q Q' A A' : Type}

/-- What a layer tells up, as the pair's: tagged with the layer. -/
def Told.lift (fa : Ab → Ab') (fx : A → A') : Told Ab A → Told Ab' A'
  | .record a => .record (fa a)
  | .answer x => .answer (fx x)

/-- What a layer is asked from above, as the pair is: tagged with the
layer. -/
def Asked.lift {R R' F F' : Type} (fr : R → R') (fu : F → F') (fq : Q → Q') :
    Asked R F Q → Asked R' F' Q'
  | .unit r o => .unit (fr r) o
  | .refusal w => .refusal (fu w)
  | .call q => .call (fq q)

/-- A refusal down of one layer of a pair, as the pair's. -/
def Item.lift {R F F' : Type} (ff : F → F') : Item R F → Item R F'
  | .unit r o => .unit r o
  | .refusal f => .refusal (ff f)

/-- What crossed one layer of a pair, as what crossed the pair: what it
hands up, what it is asked and its API calls are tagged with the layer, a
refusal down is the layer's. -/
def Ev.lift (fa : Ab → Ab') (fr : Rq → Rq') (fu : Ur → Ur') (ff : Rf → Rf') (fq : Q → Q')
    (fx : A → A') : Ev Bl Ab Rq Ur Rd Rf Q A → Ev Bl Ab' Rq' Ur' Rd Rf' Q' A'
  | .below b => .below b
  | .offered b => .offered b
  | .up t => .up (t.lift fa fx)
  | .above w => .above (w.lift fr fu fq)
  | .down d => .down (d.lift ff)

@[simp] theorem arrivals_lift (fa : Ab → Ab') (fr : Rq → Rq') (fu : Ur → Ur') (ff : Rf → Rf')
    (fq : Q → Q') (fx : A → A') (es : List (Ev Bl Ab Rq Ur Rd Rf Q A)) :
    arrivals (es.map (Ev.lift fa fr fu ff fq fx)) = arrivals es := by
  induction es with
  | nil => rfl
  | cons e es ih => cases e <;> simp [Ev.lift, ih]

end Lift

section Pair

variable {A B Bl Ab₁ Ab₂ Rq₁ Rq₂ Ur₁ Ur₂ Rd Rf Q₁ Q₂ X₁ X₂ : Type}

/-- The translated `Pair` of two layers side by side over `num`, as a
layer: the second layer's `Layer` is its own. -/
abbrev pairT (num : layer.Routed Bl) (lb : layer.Takes B Bl Ab₂ Rf Ur₂ Rq₂ Rd)
    (la : layer.Takes A Bl Ab₁ Rf Ur₁ Rq₁ Rd) :
    layer.Takes (layer.Pair A B Bl Ab₁ Rf Ur₁ Rq₁ Rd Ab₂ Ur₂ Rq₂ Rd Rq₂) Bl
      (layer.Either Ab₁ Ab₂) (layer.PairRefusal Bl Rf) (layer.Either Ur₁ Ur₂)
      (layer.Either Rq₁ Rq₂) Rd :=
  layer.Pair.Insts.Fictionet_coreLayerTakesAClause3_BelowEitherPairRefusalEitherEitherClause3_Clause0_Requested
    num lb lb.LayerInst la

/-- A pair's API: a call of either layer, answered by it. -/
def pairApi (a₁ : Api A Q₁ X₁) (a₂ : Api B Q₂ X₂) :
    Api (layer.Pair A B Bl Ab₁ Rf Ur₁ Rq₁ Rd Ab₂ Ur₂ Rq₂ Rd Rq₂) (layer.Either Q₁ Q₂)
      (layer.Either X₁ X₂) where
  call s now
    | .First q => do
      let (x, t) ← a₁.call s.first now q
      ok (.First x, { s with first := t })
    | .Second q => do
      let (x, t) ← a₂.call s.second now q
      ok (.Second x, { s with second := t })

/-- The record a pair's refusal holds: `Neither` holds the record itself;
a refusal of either layer holds what that layer's refusal holds. -/
def pairBack (back : Rf → Bl → Prop) : layer.PairRefusal Bl Rf → Bl → Prop
  | .Neither b', b => b' = b
  | .Refused f, b => back f b

/-- The record a refusal from above the pair holds: one the layer it names
handed up. -/
def pairBackUp (u₁ : Ur₁ → Ab₁ → Prop) (u₂ : Ur₂ → Ab₂ → Prop) :
    layer.Either Ur₁ Ur₂ → layer.Either Ab₁ Ab₂ → Prop
  | .First w, .First x => u₁ w x
  | .Second w, .Second x => u₂ w x
  | _, _ => False

/-- What crossed a pair's sides `H` is what crossed its first layer's `h₁`
and its second layer's `h₂`, each in its own order: each call of the pair
passed one layer's items, tagged; a record from below went to the first
layer when its number (`num`) is `n₁`, else to the second when it is `n₂`,
else it was refused with `Neither`, which holds it. -/
inductive Merge (num : layer.Routed Bl) (n₁ n₂ : U8) :
    List (Ev Bl (layer.Either Ab₁ Ab₂) (layer.Either Rq₁ Rq₂) (layer.Either Ur₁ Ur₂) Rd
      (layer.PairRefusal Bl Rf) (layer.Either Q₁ Q₂) (layer.Either X₁ X₂)) →
    List (Ev Bl Ab₁ Rq₁ Ur₁ Rd Rf Q₁ X₁) → List (Ev Bl Ab₂ Rq₂ Ur₂ Rd Rf Q₂ X₂) → Prop
  | nil : Merge num n₁ n₂ [] [] []
  | first {H h₁ h₂} (es : List (Ev Bl Ab₁ Rq₁ Ur₁ Rd Rf Q₁ X₁)) : Merge num n₁ n₂ H h₁ h₂ →
      (∀ b ∈ arrivals es, num.protocol b = ok n₁) →
      Merge num n₁ n₂ (H ++ es.map (Ev.lift .First .First .First .Refused .First .First))
        (h₁ ++ es) h₂
  | second {H h₁ h₂} (es : List (Ev Bl Ab₂ Rq₂ Ur₂ Rd Rf Q₂ X₂)) : Merge num n₁ n₂ H h₁ h₂ →
      (∀ b ∈ arrivals es, num.protocol b = ok n₂ ∧ n₂ ≠ n₁) →
      Merge num n₁ n₂ (H ++ es.map (Ev.lift .Second .Second .Second .Refused .Second .Second))
        h₁ (h₂ ++ es)
  | neither {H h₁ h₂} (b : Bl) (n : U8) : Merge num n₁ n₂ H h₁ h₂ →
      num.protocol b = ok n → n ≠ n₁ → n ≠ n₂ →
      Merge num n₁ n₂ (H ++ [.below b, .down (.refusal (.Neither b))]) h₁ h₂

/-- A pair's state: each layer keeps its own invariant, and what crossed the
pair is a merge of what crossed each, by the pair's numbers. -/
abbrev PairInv (num : layer.Routed Bl) (I₁ : A → List (Ev Bl Ab₁ Rq₁ Ur₁ Rd Rf Q₁ X₁) → Prop)
    (I₂ : B → List (Ev Bl Ab₂ Rq₂ Ur₂ Rd Rf Q₂ X₂) → Prop)
    (s : layer.Pair A B Bl Ab₁ Rf Ur₁ Rq₁ Rd Ab₂ Ur₂ Rq₂ Rd Rq₂)
    (H : List (Ev Bl (layer.Either Ab₁ Ab₂) (layer.Either Rq₁ Rq₂) (layer.Either Ur₁ Ur₂) Rd
      (layer.PairRefusal Bl Rf) (layer.Either Q₁ Q₂) (layer.Either X₁ X₂))) : Prop :=
  ∃ h₁ h₂, I₁ s.first h₁ ∧ I₂ s.second h₂ ∧ Merge num s.first_number s.second_number H h₁ h₂

open Classical in
/-- The first layer of a pair was offered from below exactly the records of
the pair whose number is the first's, in order. -/
theorem Merge.arrivals_first {num : layer.Routed Bl} {n₁ n₂ : U8} {H h₁ h₂}
    (m : Merge (Ab₁ := Ab₁) (Ab₂ := Ab₂) (Rq₁ := Rq₁) (Rq₂ := Rq₂) (Ur₁ := Ur₁) (Ur₂ := Ur₂)
      (Rd := Rd) (Rf := Rf) (Q₁ := Q₁) (Q₂ := Q₂) (X₁ := X₁) (X₂ := X₂) num n₁ n₂ H h₁ h₂) :
    arrivals h₁ = (arrivals H).filter (fun x => decide (num.protocol x = ok n₁)) := by
  induction m with
  | nil => rfl
  | first es _ hn ih =>
    rw [arrivals_append, arrivals_append, arrivals_lift, List.filter_append, ← ih]
    congr 1
    exact (List.filter_eq_self.mpr fun x hx => by simpa using hn x hx).symm
  | second es _ hn ih =>
    rw [arrivals_append, arrivals_lift, List.filter_append, ← ih]
    refine (List.append_right_eq_self.mpr (List.filter_eq_nil_iff.mpr fun x hx => ?_)).symm
    obtain ⟨e₂, ne⟩ := hn x hx
    simp only [e₂, ok.injEq, decide_eq_true_eq]
    exact fun h => ne h
  | neither b n _ hn n1 n2 ih =>
    rw [arrivals_append, List.filter_append, ← ih]
    simp [hn, n1]

open Classical in
/-- The second layer of a pair was offered from below exactly the records
of the pair whose number is the second's and not the first's, in order. -/
theorem Merge.arrivals_second {num : layer.Routed Bl} {n₁ n₂ : U8} {H h₁ h₂}
    (m : Merge (Ab₁ := Ab₁) (Ab₂ := Ab₂) (Rq₁ := Rq₁) (Rq₂ := Rq₂) (Ur₁ := Ur₁) (Ur₂ := Ur₂)
      (Rd := Rd) (Rf := Rf) (Q₁ := Q₁) (Q₂ := Q₂) (X₁ := X₁) (X₂ := X₂) num n₁ n₂ H h₁ h₂) :
    arrivals h₂ = (arrivals H).filter (fun x => decide (num.protocol x = ok n₂ ∧ n₂ ≠ n₁)) := by
  induction m with
  | nil => rfl
  | first es _ hn ih =>
    rw [arrivals_append, arrivals_lift, List.filter_append, ← ih]
    refine (List.append_right_eq_self.mpr (List.filter_eq_nil_iff.mpr fun x hx => ?_)).symm
    have e₁ := hn x hx
    simp only [e₁, ok.injEq, decide_eq_true_eq, not_and, not_not]
    exact fun h => h.symm
  | second es _ hn ih =>
    rw [arrivals_append, arrivals_append, arrivals_lift, List.filter_append, ← ih]
    congr 1
    exact (List.filter_eq_self.mpr fun x hx => by simpa using hn x hx).symm
  | neither b n _ hn n1 n2 ih =>
    rw [arrivals_append, List.filter_append, ← ih]
    simp [hn, n2]

variable {la : layer.Takes A Bl Ab₁ Rf Ur₁ Rq₁ Rd} {lb : layer.Takes B Bl Ab₂ Rf Ur₂ Rq₂ Rd}
  {a₁ : Api A Q₁ X₁} {a₂ : Api B Q₂ X₂} {num : layer.Routed Bl} {bA bB : Nat}
  {back : Rf → Bl → Prop}
  {IA : A → List (Ev Bl Ab₁ Rq₁ Ur₁ Rd Rf Q₁ X₁) → Prop}
  {IB : B → List (Ev Bl Ab₂ Rq₂ Ur₂ Rd Rf Q₂ X₂) → Prop}

theorem arrival_of {Ab Rq Ur Q X : Type} {b b' : Bl} {a : layer.Arrival Ab Rf}
    (h : b' ∈ arrivals ((Ev.below b : Ev Bl Ab Rq Ur Rd Rf Q X) :: answer a)) : b' = b := by
  cases a <;> simp [answer] at h <;> exact h

theorem pair_arrive (hA : Lawful la a₁ bA back IA) (hB : Lawful lb a₂ bB back IB)
    (total : ∀ x, ∃ n, num.protocol x = ok n)
    {s : layer.Pair A B Bl Ab₁ Rf Ur₁ Rq₁ Rd Ab₂ Ur₂ Rq₂ Rd Rq₂}
    {H : List (Ev Bl (layer.Either Ab₁ Ab₂) (layer.Either Rq₁ Rq₂) (layer.Either Ur₁ Ur₂) Rd
      (layer.PairRefusal Bl Rf) (layer.Either Q₁ Q₂) (layer.Either X₁ X₂))}
    (now : U64) (b : Bl) (inv : PairInv num IA IB s H) :
    ∃ a s', (pairT num lb la).arrive s now b = ok (a, s') ∧ Hands (pairBack back) b a ∧
      (PairInv num IA IB s' (H ++ .below b :: answer a) ∨
        (a = .Done ∧ PairInv num IA IB s' (H ++ [.offered b]))) := by
  obtain ⟨h₁, h₂, i₁, i₂, mg⟩ := inv
  obtain ⟨n, en⟩ := total b
  by_cases c1 : n = s.first_number
  · obtain ⟨x₁, s₁, e₁, hb₁, j₁⟩ := hA.arrive now b i₁
    rcases j₁ with j₁ | ⟨rfl, j₁⟩
    · have mg' := Merge.first (.below b :: answer x₁) mg (fun b' hm => by
        rw [arrival_of hm, en, c1])
      cases x₁ with
      | Done =>
        refine ⟨.Done, { s with first := s₁ }, ?_, trivial, Or.inl ⟨_, h₂, j₁, i₂, ?_⟩⟩
        · simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause3_BelowEitherPairRefusalEitherEitherClause3_Clause0_Requested.arrive,
            en, c1, e₁]
        · simpa [answer, Ev.lift] using mg'
      | Up x =>
        refine ⟨.Up (.First x), { s with first := s₁ }, ?_, trivial, Or.inl ⟨_, h₂, j₁, i₂, ?_⟩⟩
        · simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause3_BelowEitherPairRefusalEitherEitherClause3_Clause0_Requested.arrive,
            en, c1, e₁]
        · simpa [answer, Ev.lift, Told.lift] using mg'
      | Refused f =>
        refine ⟨.Refused (.Refused f), { s with first := s₁ }, ?_, hb₁,
          Or.inl ⟨_, h₂, j₁, i₂, ?_⟩⟩
        · simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause3_BelowEitherPairRefusalEitherEitherClause3_Clause0_Requested.arrive,
            en, c1, e₁]
        · simpa [answer, Ev.lift, Item.lift] using mg'
    · have mg' := Merge.first [.offered b] mg (fun b' hm => by
        simp at hm; rw [hm, en, c1])
      refine ⟨.Done, { s with first := s₁ }, ?_, trivial, Or.inr ⟨rfl, _, h₂, j₁, i₂, ?_⟩⟩
      · simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause3_BelowEitherPairRefusalEitherEitherClause3_Clause0_Requested.arrive,
          en, c1, e₁]
      · simpa [Ev.lift] using mg'
  by_cases c2 : n = s.second_number
  · have c1' : ¬ s.second_number = s.first_number := c2 ▸ c1
    obtain ⟨x₂, s₂, e₂, hb₂, j₂⟩ := hB.arrive now b i₂
    rcases j₂ with j₂ | ⟨rfl, j₂⟩
    · have mg' := Merge.second (.below b :: answer x₂) mg (fun b' hm => by
        rw [arrival_of hm, en, c2]
        exact ⟨rfl, fun h => c1 (c2.trans h)⟩)
      cases x₂ with
      | Done =>
        refine ⟨.Done, { s with second := s₂ }, ?_, trivial, Or.inl ⟨h₁, _, i₁, j₂, ?_⟩⟩
        · simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause3_BelowEitherPairRefusalEitherEitherClause3_Clause0_Requested.arrive,
            en, c2, c1', e₂]
        · simpa [answer, Ev.lift] using mg'
      | Up x =>
        refine ⟨.Up (.Second x), { s with second := s₂ }, ?_, trivial,
          Or.inl ⟨h₁, _, i₁, j₂, ?_⟩⟩
        · simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause3_BelowEitherPairRefusalEitherEitherClause3_Clause0_Requested.arrive,
            en, c2, c1', e₂]
        · simpa [answer, Ev.lift, Told.lift] using mg'
      | Refused f =>
        refine ⟨.Refused (.Refused f), { s with second := s₂ }, ?_, hb₂,
          Or.inl ⟨h₁, _, i₁, j₂, ?_⟩⟩
        · simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause3_BelowEitherPairRefusalEitherEitherClause3_Clause0_Requested.arrive,
            en, c2, c1', e₂]
        · simpa [answer, Ev.lift, Item.lift] using mg'
    · have mg' := Merge.second [.offered b] mg (fun b' hm => by
        simp at hm; rw [hm, en, c2]; exact ⟨rfl, fun h => c1 (c2.trans h)⟩)
      refine ⟨.Done, { s with second := s₂ }, ?_, trivial, Or.inr ⟨rfl, h₁, _, i₁, j₂, ?_⟩⟩
      · simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause3_BelowEitherPairRefusalEitherEitherClause3_Clause0_Requested.arrive,
          en, c2, c1', e₂]
      · simpa [Ev.lift] using mg'
  · refine ⟨.Refused (.Neither b), s, ?_, rfl, Or.inl ⟨h₁, h₂, i₁, i₂, ?_⟩⟩
    · simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause3_BelowEitherPairRefusalEitherEitherClause3_Clause0_Requested.arrive,
        en, c1, c2]
    · simpa [answer] using Merge.neither b n mg en c1 c2

theorem pair_call (hA : Lawful la a₁ bA back IA) (hB : Lawful lb a₂ bB back IB)
    {s : layer.Pair A B Bl Ab₁ Rf Ur₁ Rq₁ Rd Ab₂ Ur₂ Rq₂ Rd Rq₂}
    {H : List (Ev Bl (layer.Either Ab₁ Ab₂) (layer.Either Rq₁ Rq₂) (layer.Either Ur₁ Ur₂) Rd
      (layer.PairRefusal Bl Rf) (layer.Either Q₁ Q₂) (layer.Either X₁ X₂))}
    (now : U64) (q : layer.Either Q₁ Q₂) (inv : PairInv num IA IB s H) :
    ∃ x s', (pairApi (Bl := Bl) (Ab₁ := Ab₁) (Rf := Rf) (Ur₁ := Ur₁) (Rq₁ := Rq₁) (Rd := Rd)
        (Ab₂ := Ab₂) (Ur₂ := Ur₂) (Rq₂ := Rq₂) a₁ a₂).call s now q = ok (x, s') ∧
      PairInv num IA IB s' (H ++ [.above (.call q), .up (.answer x)]) := by
  obtain ⟨h₁, h₂, i₁, i₂, mg⟩ := inv
  cases q with
  | First q =>
    obtain ⟨x, t, e, j⟩ := hA.call now q i₁
    refine ⟨.First x, { s with first := t }, by simp [pairApi, e], _, h₂, j, i₂, ?_⟩
    simpa [Ev.lift, Asked.lift, Told.lift] using
      Merge.first [.above (.call q), .up (.answer x)] mg (by simp)
  | Second q =>
    obtain ⟨x, t, e, j⟩ := hB.call now q i₂
    refine ⟨.Second x, { s with second := t }, by simp [pairApi, e], h₁, _, i₁, j, ?_⟩
    simpa [Ev.lift, Asked.lift, Told.lift] using
      Merge.second [.above (.call q), .up (.answer x)] mg (by simp)

theorem pair_header (hA : Lawful la a₁ bA back IA) (hB : Lawful lb a₂ bB back IB)
    {s : layer.Pair A B Bl Ab₁ Rf Ur₁ Rq₁ Rd Ab₂ Ur₂ Rq₂ Rd Rq₂}
    {H : List (Ev Bl (layer.Either Ab₁ Ab₂) (layer.Either Rq₁ Rq₂) (layer.Either Ur₁ Ur₂) Rd
      (layer.PairRefusal Bl Rf) (layer.Either Q₁ Q₂) (layer.Either X₁ X₂))}
    (rq : layer.Either Rq₁ Rq₂) (inv : PairInv num IA IB s H) :
    ∃ o, (pairT num lb la).LayerInst.header s rq = ok o ∧
      ∀ hd, o = some hd → hd.len.val ≤ max bA bB ∧ hd.least.val ≤ max bA bB ∧
        ∀ (now : U64) (out : Slice U8), hd.len.val ≤ out.length →
          ∃ s' out', (pairT num lb la).LayerInst.wrap s now rq out = ok (s', out') ∧
            out'.length = out.length ∧ out'.val.drop hd.len.val = out.val.drop hd.len.val ∧
            PairInv num IA IB s' (H ++ [.above (.unit rq (out.val.drop hd.len.val)),
              .down (.unit hd.requested (pad hd.least.val out'.val))]) := by
  obtain ⟨h₁, h₂, i₁, i₂, mg⟩ := inv
  cases rq with
  | First r =>
    obtain ⟨o, e, k⟩ := hA.header r i₁
    refine ⟨o, by
      simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause3_Clause0_Requested.header, e],
      fun hd ho => ?_⟩
    obtain ⟨bd, bl, k⟩ := k hd ho
    refine ⟨le_max_of_le_left bd, le_max_of_le_left bl, fun now out hl => ?_⟩
    obtain ⟨s', out', ew, l', d', j'⟩ := k now out hl
    refine ⟨{ s with first := s' }, out', by
      simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause3_Clause0_Requested.wrap, ew],
      l', d', _, h₂, j', i₂, ?_⟩
    simpa [Ev.lift, Asked.lift, Item.lift] using
      Merge.first [.above (.unit r (out.val.drop hd.len.val)), .down (.unit hd.requested (pad hd.least.val out'.val))]
        mg (by simp)
  | Second r =>
    obtain ⟨o, e, k⟩ := hB.header r i₂
    refine ⟨o, by
      simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause3_Clause0_Requested.header, e],
      fun hd ho => ?_⟩
    obtain ⟨bd, bl, k⟩ := k hd ho
    refine ⟨le_max_of_le_right bd, le_max_of_le_right bl, fun now out hl => ?_⟩
    obtain ⟨s', out', ew, l', d', j'⟩ := k now out hl
    refine ⟨{ s with second := s' }, out', by
      simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause3_Clause0_Requested.wrap, ew],
      l', d', h₁, _, i₁, j', ?_⟩
    simpa [Ev.lift, Asked.lift, Item.lift] using
      Merge.second [.above (.unit r (out.val.drop hd.len.val)), .down (.unit hd.requested (pad hd.least.val out'.val))]
        mg (by simp)

theorem pair_want (hA : Lawful la a₁ bA back IA) (hB : Lawful lb a₂ bB back IB)
    {s : layer.Pair A B Bl Ab₁ Rf Ur₁ Rq₁ Rd Ab₂ Ur₂ Rq₂ Rd Rq₂}
    {H : List (Ev Bl (layer.Either Ab₁ Ab₂) (layer.Either Rq₁ Rq₂) (layer.Either Ur₁ Ur₂) Rd
      (layer.PairRefusal Bl Rf) (layer.Either Q₁ Q₂) (layer.Either X₁ X₂))}
    (now : U64) (rq : layer.Either Rq₁ Rq₂) (inv : PairInv num IA IB s H) :
    ∃ s', (pairT num lb la).LayerInst.want s now rq = ok s' ∧ PairInv num IA IB s' H := by
  obtain ⟨h₁, h₂, i₁, i₂, mg⟩ := inv
  cases rq with
  | First r =>
    obtain ⟨s', e, j⟩ := hA.want now r i₁
    exact ⟨{ s with first := s' }, by
      simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause3_Clause0_Requested.want, e],
      h₁, h₂, j, i₂, mg⟩
  | Second r =>
    obtain ⟨s', e, j⟩ := hB.want now r i₂
    exact ⟨{ s with second := s' }, by
      simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause3_Clause0_Requested.want, e],
      h₁, h₂, i₁, j, mg⟩

theorem pair_wake (hA : Lawful la a₁ bA back IA) (hB : Lawful lb a₂ bB back IB)
    {s : layer.Pair A B Bl Ab₁ Rf Ur₁ Rq₁ Rd Ab₂ Ur₂ Rq₂ Rd Rq₂}
    {H : List (Ev Bl (layer.Either Ab₁ Ab₂) (layer.Either Rq₁ Rq₂) (layer.Either Ur₁ Ur₂) Rd
      (layer.PairRefusal Bl Rf) (layer.Either Q₁ Q₂) (layer.Either X₁ X₂))}
    (inv : PairInv num IA IB s H) : ∃ w, (pairT num lb la).LayerInst.wake s = ok w := by
  obtain ⟨h₁, h₂, i₁, i₂, -⟩ := inv
  obtain ⟨w₁, e₁⟩ := hA.wake i₁
  obtain ⟨w₂, e₂⟩ := hB.wake i₂
  by_cases c : w₁.val < w₂.val
  · exact ⟨w₁, by
      simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause3_Clause0_Requested.wake,
        e₁, e₂, c]⟩
  · exact ⟨w₂, by
      simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause3_Clause0_Requested.wake,
        e₁, e₂, c]⟩

theorem pair_prepare (hA : Lawful la a₁ bA back IA) (hB : Lawful lb a₂ bB back IB)
    {s : layer.Pair A B Bl Ab₁ Rf Ur₁ Rq₁ Rd Ab₂ Ur₂ Rq₂ Rd Rq₂}
    {H : List (Ev Bl (layer.Either Ab₁ Ab₂) (layer.Either Rq₁ Rq₂) (layer.Either Ur₁ Ur₂) Rd
      (layer.PairRefusal Bl Rf) (layer.Either Q₁ Q₂) (layer.Either X₁ X₂))}
    (now : U64) (inv : PairInv num IA IB s H) :
    ∃ o s', (pairT num lb la).LayerInst.prepare s now = ok (o, s') ∧ PairInv num IA IB s' H ∧
      ∀ hd, o = some hd → hd.len.val ≤ max bA bB ∧ ∀ out : Slice U8, out.length = hd.len.val →
        ∃ s'' out', (pairT num lb la).LayerInst.emit s' now out = ok (s'', out') ∧
          out'.length = hd.len.val ∧
          PairInv num IA IB s'' (H ++ [.down (.unit hd.requested out'.val)]) := by
  obtain ⟨h₁, h₂, i₁, i₂, mg⟩ := inv
  -- An output of the first layer, written by its `emit`.
  have viaFirst : ∀ (t : A) (s₀ : layer.Pair A B Bl Ab₁ Rf Ur₁ Rq₁ Rd Ab₂ Ur₂ Rq₂ Rd Rq₂)
      (hd : layer.Header Rd), s₀.first = t →
      s₀.second = s.second → s₀.first_number = s.first_number →
      s₀.second_number = s.second_number → s₀.turn = .First →
      (∀ out : Slice U8, out.length = hd.len.val → ∃ s'' out',
        la.LayerInst.emit t now out = ok (s'', out') ∧
        out'.length = hd.len.val ∧ IA s'' (h₁ ++ [.down (.unit hd.requested out'.val)])) →
      ∀ out : Slice U8, out.length = hd.len.val →
        ∃ s'' out', (pairT num lb la).LayerInst.emit s₀ now out = ok (s'', out') ∧
          out'.length = hd.len.val ∧
          PairInv num IA IB s'' (H ++ [.down (.unit hd.requested out'.val)]) := by
    intro t s₀ hd e1 e2 n1 n2 tu k out hl
    obtain ⟨t', out', ee, l', j'⟩ := k out hl
    refine ⟨{ s₀ with first := t', turn := .Second }, out', ?_, l', _, h₂, j', ?_, ?_⟩
    · simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause3_Clause0_Requested.emit, tu, e1,
        ee]
    · simpa [e2] using i₂
    · simpa [n1, n2, Ev.lift, Item.lift] using Merge.first [.down (.unit hd.requested out'.val)] mg
        (by simp)
  have viaSecond : ∀ (t : B) (s₀ : layer.Pair A B Bl Ab₁ Rf Ur₁ Rq₁ Rd Ab₂ Ur₂ Rq₂ Rd Rq₂)
      (hd : layer.Header Rd), s₀.second = t →
      s₀.first = s.first → s₀.first_number = s.first_number →
      s₀.second_number = s.second_number → s₀.turn = .Second →
      (∀ out : Slice U8, out.length = hd.len.val → ∃ s'' out',
        lb.LayerInst.emit t now out = ok (s'', out') ∧
        out'.length = hd.len.val ∧ IB s'' (h₂ ++ [.down (.unit hd.requested out'.val)])) →
      ∀ out : Slice U8, out.length = hd.len.val →
        ∃ s'' out', (pairT num lb la).LayerInst.emit s₀ now out = ok (s'', out') ∧
          out'.length = hd.len.val ∧
          PairInv num IA IB s'' (H ++ [.down (.unit hd.requested out'.val)]) := by
    intro t s₀ hd e2 e1 n1 n2 tu k out hl
    obtain ⟨t', out', ee, l', j'⟩ := k out hl
    refine ⟨{ s₀ with second := t', turn := .First }, out', ?_, l', h₁, _, ?_, j', ?_⟩
    · simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause3_Clause0_Requested.emit, tu, e2,
        ee]
    · simpa [e1] using i₁
    · simpa [n1, n2, Ev.lift, Item.lift] using Merge.second [.down (.unit hd.requested out'.val)] mg
        (by simp)
  cases ht : s.turn with
  | First =>
    obtain ⟨o₁, s₁, ep₁, j₁, k₁⟩ := hA.prepare now i₁
    cases o₁ with
    | some hd₁ =>
      refine ⟨some hd₁, { s with first := s₁, turn := .First }, ?_, ⟨h₁, h₂, j₁, i₂, mg⟩, ?_⟩
      · simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause3_Clause0_Requested.prepare, ht,
          ep₁]
      · rintro hd ⟨⟩
        obtain ⟨bd, k⟩ := k₁ hd₁ rfl
        exact ⟨le_max_of_le_left bd, viaFirst s₁ _ hd₁ rfl rfl rfl rfl rfl k⟩
    | none =>
      obtain ⟨o₂, s₂, ep₂, j₂, k₂⟩ := hB.prepare now i₂
      cases o₂ with
      | none =>
        refine ⟨none, { s with first := s₁, second := s₂, turn := .First }, ?_,
          ⟨h₁, h₂, j₁, j₂, mg⟩, fun hd h => by cases h⟩
        simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause3_Clause0_Requested.prepare, ht,
          ep₁, ep₂]
      | some hd₂ =>
        refine ⟨some hd₂, { s with first := s₁, second := s₂, turn := .Second }, ?_,
          ⟨h₁, h₂, j₁, j₂, mg⟩, ?_⟩
        · simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause3_Clause0_Requested.prepare,
            ht, ep₁, ep₂]
        · rintro hd ⟨⟩
          obtain ⟨bd, k⟩ := k₂ hd₂ rfl
          refine ⟨le_max_of_le_right bd, fun out hl => ?_⟩
          obtain ⟨t', out', ee, l', j'⟩ := k out hl
          refine ⟨{ s with first := s₁, second := t', turn := .First }, out', ?_, l', h₁, _, j₁, j',
            ?_⟩
          · simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause3_Clause0_Requested.emit, ee]
          · simpa [Ev.lift, Item.lift] using Merge.second [.down (.unit hd₂.requested out'.val)] mg
              (by simp)
  | Second =>
    obtain ⟨o₂, s₂, ep₂, j₂, k₂⟩ := hB.prepare now i₂
    cases o₂ with
    | some hd₂ =>
      refine ⟨some hd₂, { s with second := s₂, turn := .Second }, ?_, ⟨h₁, h₂, i₁, j₂, mg⟩, ?_⟩
      · simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause3_Clause0_Requested.prepare, ht,
          ep₂]
      · rintro hd ⟨⟩
        obtain ⟨bd, k⟩ := k₂ hd₂ rfl
        exact ⟨le_max_of_le_right bd, viaSecond s₂ _ hd₂ rfl rfl rfl rfl rfl k⟩
    | none =>
      obtain ⟨o₁, s₁, ep₁, j₁, k₁⟩ := hA.prepare now i₁
      cases o₁ with
      | none =>
        refine ⟨none, { s with first := s₁, second := s₂, turn := .Second }, ?_,
          ⟨h₁, h₂, j₁, j₂, mg⟩, fun hd h => by cases h⟩
        simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause3_Clause0_Requested.prepare, ht,
          ep₁, ep₂]
      | some hd₁ =>
        refine ⟨some hd₁, { s with first := s₁, second := s₂, turn := .First }, ?_,
          ⟨h₁, h₂, j₁, j₂, mg⟩, ?_⟩
        · simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause3_Clause0_Requested.prepare,
            ht, ep₁, ep₂]
        · rintro hd ⟨⟩
          obtain ⟨bd, k⟩ := k₁ hd₁ rfl
          refine ⟨le_max_of_le_left bd, fun out hl => ?_⟩
          obtain ⟨t', out', ee, l', j'⟩ := k out hl
          refine ⟨{ s with first := t', second := s₂, turn := .Second }, out', ?_, l', _, h₂, j', j₂,
            ?_⟩
          · simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause3_Clause0_Requested.emit, ee]
          · simpa [Ev.lift, Item.lift] using Merge.first [.down (.unit hd₁.requested out'.val)] mg
              (by simp)

/-- A pair is lawful when both its layers are, refusing with refusals read
by one relation, and the number of every record from below can be read. -/
theorem pair_lawful (hA : Lawful la a₁ bA back IA) (hB : Lawful lb a₂ bB back IB)
    (total : ∀ x, ∃ n, num.protocol x = ok n) :
    Lawful (pairT num lb la)
      (pairApi (Bl := Bl) (Ab₁ := Ab₁) (Rf := Rf) (Ur₁ := Ur₁) (Rq₁ := Rq₁) (Rd := Rd)
        (Ab₂ := Ab₂) (Ur₂ := Ur₂) (Rq₂ := Rq₂) a₁ a₂)
      (max bA bB) (pairBack back) (PairInv num IA IB) where
  arrive now b inv := pair_arrive hA hB total now b inv
  call now q inv := pair_call hA hB now q inv
  header rq inv := pair_header hA hB rq inv
  want now rq inv := pair_want hA hB now rq inv
  prepare now inv := pair_prepare hA hB now inv
  wake inv := pair_wake hA hB inv

/-- A pair takes a refusal of what it handed up: `Pair::refused` gives it to
the layer it names, which handed up the record it holds. -/
theorem pair_answers {u₁ : Ur₁ → Ab₁ → Prop} {u₂ : Ur₂ → Ab₂ → Prop}
    (hA : Lawful la a₁ bA back IA) (hB : Lawful lb a₂ bB back IB) (aA : Answers la u₁ IA)
    (aB : Answers lb u₂ IB) (total : ∀ x, ∃ n, num.protocol x = ok n) :
    Answers (pairT num lb la) (pairBackUp u₁ u₂) (PairInv num IA IB) where
  refused := by
    intro s H s' now b x why inv ea hb
    obtain ⟨h₁, h₂, i₁, i₂, mg⟩ := inv
    obtain ⟨n, en⟩ := total b
    by_cases c1 : n = s.first_number
    · obtain ⟨x₁, s₁, e₁, -, -⟩ := hA.arrive now b i₁
      cases x₁ with
      | Done =>
        simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause3_BelowEitherPairRefusalEitherEitherClause3_Clause0_Requested.arrive,
          en, c1, e₁] at ea
      | Refused w =>
        simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause3_BelowEitherPairRefusalEitherEitherClause3_Clause0_Requested.arrive,
          en, c1, e₁] at ea
      | Up y =>
        simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause3_BelowEitherPairRefusalEitherEitherClause3_Clause0_Requested.arrive,
          en, c1, e₁] at ea
        obtain ⟨rfl, rfl⟩ := ea
        cases why with
        | First w =>
          obtain ⟨s₂, er, j₂⟩ := aA.refused now b y w i₁ e₁ hb
          refine ⟨{ s with first := s₂ }, ?_, _, h₂, j₂, i₂, ?_⟩
          · simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause3_BelowEitherPairRefusalEitherEitherClause3_Clause0_Requested.refused,
              er]
          · simpa [Ev.lift, Told.lift, Asked.lift] using Merge.first
              [.below b, .up (.record y), .above (.refusal w)]
              mg (fun b' hm => by simp at hm; rw [hm, en, c1])
        | Second w => exact absurd hb (by simp [pairBackUp])
    by_cases c2 : n = s.second_number
    · have c1' : ¬ s.second_number = s.first_number := c2 ▸ c1
      obtain ⟨x₂, s₂, e₂, -, -⟩ := hB.arrive now b i₂
      cases x₂ with
      | Done =>
        simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause3_BelowEitherPairRefusalEitherEitherClause3_Clause0_Requested.arrive,
          en, c2, c1', e₂] at ea
      | Refused w =>
        simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause3_BelowEitherPairRefusalEitherEitherClause3_Clause0_Requested.arrive,
          en, c2, c1', e₂] at ea
      | Up y =>
        simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause3_BelowEitherPairRefusalEitherEitherClause3_Clause0_Requested.arrive,
          en, c2, c1', e₂] at ea
        obtain ⟨rfl, rfl⟩ := ea
        cases why with
        | Second w =>
          obtain ⟨s₃, er, j₃⟩ := aB.refused now b y w i₂ e₂ hb
          refine ⟨{ s with second := s₃ }, ?_, h₁, _, i₁, j₃, ?_⟩
          · simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause3_BelowEitherPairRefusalEitherEitherClause3_Clause0_Requested.refused,
              er]
          · simpa [Ev.lift, Told.lift, Asked.lift] using Merge.second
              [.below b, .up (.record y), .above (.refusal w)]
              mg (fun b' hm => by simp at hm; rw [hm, en, c2]; exact ⟨rfl, c1'⟩)
        | First w => exact absurd hb (by simp [pairBackUp])
    · simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause3_BelowEitherPairRefusalEitherEitherClause3_Clause0_Requested.arrive,
        en, c1, c2] at ea

/-- A pair pads nothing behind its header when neither of its layers
does. -/
theorem pair_padsNothing (pA : PadsNothing la (fun t => ∃ h, IA t h))
    (pB : PadsNothing lb (fun t => ∃ h, IB t h)) :
    PadsNothing (pairT num lb la) (fun t => ∃ H, PairInv num IA IB t H) := by
  rintro s rq hd ⟨H, h₁, h₂, i₁, i₂, -⟩ e
  cases rq with
  | First r =>
    exact pA s.first r hd ⟨h₁, i₁⟩ (by
      simpa [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause3_Clause0_Requested.header] using e)
  | Second r =>
    exact pB s.second r hd ⟨h₂, i₂⟩ (by
      simpa [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause3_Clause0_Requested.header] using e)

end Pair

/-! ## Every state the calls bring a join to -/

section ReachJoin

variable {S Bl Ab Rq Rd Rf Ur Q A : Type}

/-- A lawful layer that takes refusals of what it handed up keeps its
invariant in every state the calls bring it to. -/
theorem Lawful.reach {m : layer.Takes S Bl Ab Rf Ur Rq Rd} {api : Api S Q A} {bound : Nat}
    {back : Rf → Bl → Prop} {backUp : Ur → Ab → Prop}
    {Inv : S → List (Ev Bl Ab Rq Ur Rd Rf Q A) → Prop} (hm : Lawful m api bound back Inv)
    (ha : Answers m backUp Inv) {s₀ s : S} (run : Reach m api backUp s₀ s)
    {h : List (Ev Bl Ab Rq Ur Rd Rf Q A)} (i : Inv s₀ h) : ∃ h', Inv s h' := by
  induction run with
  | start => exact ⟨h, i⟩
  | arrive _ e ih =>
    obtain ⟨h₁, i₁⟩ := ih
    obtain ⟨a, s', e', -, j⟩ := hm.arrive _ _ i₁
    rw [e] at e'
    simp only [ok.injEq, Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    rcases j with j | ⟨-, j⟩
    · exact ⟨_, j⟩
    · exact ⟨_, j⟩
  | refused _ ea hb er ih =>
    obtain ⟨h₁, i₁⟩ := ih
    obtain ⟨s₂, er', j⟩ := ha.refused _ _ _ _ i₁ ea hb
    rw [er] at er'
    simp only [ok.injEq] at er'
    subst er'
    exact ⟨_, j⟩
  | call _ e ih =>
    obtain ⟨h₁, i₁⟩ := ih
    obtain ⟨x, s', e', j⟩ := hm.call _ _ i₁
    rw [e] at e'
    simp only [ok.injEq, Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    exact ⟨_, j⟩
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
    obtain ⟨-, -, k⟩ := k _ rfl
    obtain ⟨s', out', ew', -, -, j⟩ := k _ _ hl
    rw [ew] at ew'
    simp only [ok.injEq, Prod.mk.injEq] at ew'
    obtain ⟨rfl, rfl⟩ := ew'
    exact ⟨_, j⟩

/-- `PadsNothing` on the states related to some log and what crossed, as
the joins read it. -/
theorem PadsNothing.ofRel {E : Type} {m : layer.Takes S Bl Ab Rf Ur Rq Rd}
    {Rel : S → List E → List (Ev Bl Ab Rq Ur Rd Rf Q A) → Prop}
    (p : PadsNothing m (fun t => ∃ l h, Rel t l h)) :
    PadsNothing m (fun t => ∃ h, ∃ l, Rel t l h) :=
  fun s rq hd ⟨h, l, r⟩ e => p s rq hd ⟨l, h, r⟩ e

end ReachJoin

section Whole

variable {E₁ B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ E₄ B₄ U₄ W₄ D₄ : Type}

/-- Two parts joined by calls, each meeting its own RFC spec: each part's
log is allowed by its own RFC spec, took exactly what crossed its sides,
read, and made exactly what it handed over, and the parts are linked. -/
structure Joined {Bl Ab Ab' Rq Rq' Rd Rf Ur Ur' Q A Q' A' : Type} (r₁ : Rfc E₁ B₁ U₁ W₁ D₁)
    (rd₁ : Reading B₁ U₁ W₁ D₁ Bl (Told Ab A) (Asked Rq Ur Q) (Item Rd Rf))
    (r₂ : Rfc E₂ B₂ U₂ W₂ D₂)
    (rd₂ : Reading B₂ U₂ W₂ D₂ Ab (Told Ab' A') (Asked Rq' Ur' Q') (Item Rq Ur))
    (l₁ : List E₁) (h₁ : List (Ev Bl Ab Rq Ur Rd Rf Q A)) (l₂ : List E₂)
    (h₂ : List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A')) : Prop where
  lower : Kept r₁ rd₁ l₁ h₁
  upper : Kept r₂ rd₂ l₂ h₂
  linked : Linked h₁ h₂

/-- A lower part joined by calls to a pair of upper parts, each meeting its
own RFC spec: each part's log is allowed by its own RFC spec, took exactly
what crossed its sides, read, and made exactly what it handed over; the
records the lower part handed up are what was offered to the pair, what it
took from above is what the pair handed down, refusals included, and what
crossed the pair is a merge of what crossed its two parts by the numbers
`n₁` and `n₂`. -/
structure JoinedPair {Bl Ab Ab₁ Ab₂ Rq Rq₁ Rq₂ Rd Rf Rf' Ur₁ Ur₂ Q A Q₃ X₃ Q₄ X₄ : Type}
    (r : Rfc E₁ B₁ U₁ W₁ D₁)
    (rd : Reading B₁ U₁ W₁ D₁ Bl (Told Ab A) (Asked Rq (layer.PairRefusal Ab Rf') Q)
      (Item Rd Rf))
    (r₃ : Rfc E₃ B₃ U₃ W₃ D₃)
    (rd₃ : Reading B₃ U₃ W₃ D₃ Ab (Told Ab₁ X₃) (Asked Rq₁ Ur₁ Q₃) (Item Rq Rf'))
    (r₄ : Rfc E₄ B₄ U₄ W₄ D₄)
    (rd₄ : Reading B₄ U₄ W₄ D₄ Ab (Told Ab₂ X₄) (Asked Rq₂ Ur₂ Q₄) (Item Rq Rf'))
    (num : layer.Routed Ab) (n₁ n₂ : U8) (l : List E₁)
    (h : List (Ev Bl Ab Rq (layer.PairRefusal Ab Rf') Rd Rf Q A)) (l₃ : List E₃)
    (h₃ : List (Ev Ab Ab₁ Rq₁ Ur₁ Rq Rf' Q₃ X₃)) (l₄ : List E₄)
    (h₄ : List (Ev Ab Ab₂ Rq₂ Ur₂ Rq Rf' Q₄ X₄))
    (H : List (Ev Ab (layer.Either Ab₁ Ab₂) (layer.Either Rq₁ Rq₂) (layer.Either Ur₁ Ur₂) Rq
      (layer.PairRefusal Ab Rf') (layer.Either Q₃ Q₄) (layer.Either X₃ X₄))) : Prop where
  lower : Kept r rd l h
  first : Kept r₃ rd₃ l₃ h₃
  second : Kept r₄ rd₄ l₄ h₄
  linked : Linked h H
  merge : Merge num n₁ n₂ H h₃ h₄

/-- Read in RFC terms: what the upper part's events took from below is its
reading of the records it took, which the lower part's events made up (the
lower part's outputs up are exactly the records offered to the upper part);
and what the lower part's events took from above is its reading of the very
items the upper part's events made down. -/
theorem Joined.rfc {Bl Ab Ab' Rq Rq' Rd Rf Ur Ur' Q A Q' A' : Type} {r₁ : Rfc E₁ B₁ U₁ W₁ D₁}
    {rd₁ : Reading B₁ U₁ W₁ D₁ Bl (Told Ab A) (Asked Rq Ur Q) (Item Rd Rf)}
    {r₂ : Rfc E₂ B₂ U₂ W₂ D₂}
    {rd₂ : Reading B₂ U₂ W₂ D₂ Ab (Told Ab' A') (Asked Rq' Ur' Q') (Item Rq Ur)}
    {l₁ : List E₁} {h₁ : List (Ev Bl Ab Rq Ur Rd Rf Q A)} {l₂ : List E₂}
    {h₂ : List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A')} (j : Joined r₁ rd₁ r₂ rd₂ l₁ h₁ l₂ h₂) :
    (l₂.flatMap r₂.below = tookBelow rd₂ [] h₂ ∧
      List.Forall₂ rd₁.up ((arrivals h₂).map Told.record) (r₁.madeUp l₁)) ∧
    (l₁.flatMap r₁.above = tookAbove rd₁ [] h₁ ∧ aboves h₁ = (downs h₂).map Item.asked ∧
      List.Forall₂ rd₂.down (downs h₂) (r₂.madeDown l₂)) := by
  refine ⟨⟨j.upper.below, ?_⟩, ⟨j.lower.above, j.linked.down, j.upper.down⟩⟩
  rw [← j.linked.up]; exact j.lower.up

variable {L U Bl Ab Ab' Rq Rq' Rd Rf Ur Ur' Q A Q' A' : Type}

/-- **Two layers chained.** A lower and an upper layer, each meeting its own
RFC spec, the upper refusing with refusals the lower reads by the same
relation, chained: every state the calls bring the chain to, from two layers
just built, has the two parts joined. -/
theorem chain_reach_joined {lo : layer.Takes L Bl Ab Rf Ur Rq Rd}
    {up : layer.Takes U Ab Ab' Ur Ur' Rq' Rq} {api₁ : Api L Q A} {api₂ : Api U Q' A'}
    {r₁ : Rfc E₁ B₁ U₁ W₁ D₁}
    {rd₁ : Reading B₁ U₁ W₁ D₁ Bl (Told Ab A) (Asked Rq Ur Q) (Item Rd Rf)}
    {r₂ : Rfc E₂ B₂ U₂ W₂ D₂}
    {rd₂ : Reading B₂ U₂ W₂ D₂ Ab (Told Ab' A') (Asked Rq' Ur' Q') (Item Rq Ur)}
    {b₁ b₂ : Nat} {back : Rf → Bl → Prop} {backM : Ur → Ab → Prop} {backU : Ur' → Ab' → Prop}
    {Rel₁ : L → List E₁ → List (Ev Bl Ab Rq Ur Rd Rf Q A) → Prop}
    {Rel₂ : U → List E₂ → List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A') → Prop}
    (m₁ : MeetsRfc lo api₁ r₁ rd₁ b₁ back backM Rel₁)
    (m₂ : MeetsRfc up api₂ r₂ rd₂ b₂ backM backU Rel₂)
    (p₂ : PadsNothing up (fun t => ∃ l h, Rel₂ t l h)) (hb : b₁ + b₂ ≤ Usize.max)
    {s₀ s : layer.Chain L U Bl Ab Rf Ur Rq Rd Ab' Ur' Rq' Rq Rq'}
    (run : Reach (chainT up lo) (chainApi (L := L) (Bl := Bl) (Rf := Rf) (Rd := Rd) api₂) backU
      s₀ s)
    (start₁ : Rel₁ s₀.lower [] []) (start₂ : Rel₂ s₀.upper [] []) :
    ∃ l₁ h₁ l₂ h₂, Rel₁ s.lower l₁ h₁ ∧ Rel₂ s.upper l₂ h₂ ∧
      Joined r₁ rd₁ r₂ rd₂ l₁ h₁ l₂ h₂ := by
  have hc := chain_lawful m₁.lawful m₁.answers m₂.lawful p₂.ofRel hb
  have ha := chain_answers m₁.lawful m₁.answers m₂.lawful m₂.answers
  obtain ⟨H, h₁, h₂, ⟨l₁, rel₁⟩, ⟨l₂, rel₂⟩, lk, -⟩ :=
    hc.reach ha run (h := []) ⟨[], [], ⟨[], start₁⟩, ⟨[], start₂⟩, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl,
      rfl⟩
  exact ⟨l₁, h₁, l₂, h₂, rel₁, rel₂, m₁.kept rel₁, m₂.kept rel₂, lk⟩

variable {A₀ B₀ Ab₁ Ab₂ Rq₁ Rq₂ Rf' Ur₁ Ur₂ Q₃ X₃ Q₄ X₄ : Type}

/-- **A layer under a pair.** A lower layer and two upper layers side by
side over it, each meeting its own RFC spec, the two upper layers refusing
with refusals the lower reads by one relation: every state the calls bring
`Chain lower (Pair first second)` to, from layers just built, has the three
parts joined, each upper layer having been offered exactly the records whose
number is its own (`Merge.arrivals_first`, `Merge.arrivals_second`). -/
theorem chain_pair_reach_joined
    {lo : layer.Takes L Bl Ab Rf (layer.PairRefusal Ab Rf') Rq Rd}
    {la : layer.Takes A₀ Ab Ab₁ Rf' Ur₁ Rq₁ Rq} {lb : layer.Takes B₀ Ab Ab₂ Rf' Ur₂ Rq₂ Rq}
    {api : Api L Q A} {a₃ : Api A₀ Q₃ X₃} {a₄ : Api B₀ Q₄ X₄}
    {num : layer.Routed Ab} {r : Rfc E₁ B₁ U₁ W₁ D₁}
    {rd : Reading B₁ U₁ W₁ D₁ Bl (Told Ab A) (Asked Rq (layer.PairRefusal Ab Rf') Q)
      (Item Rd Rf)}
    {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
    {rd₃ : Reading B₃ U₃ W₃ D₃ Ab (Told Ab₁ X₃) (Asked Rq₁ Ur₁ Q₃) (Item Rq Rf')}
    {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
    {rd₄ : Reading B₄ U₄ W₄ D₄ Ab (Told Ab₂ X₄) (Asked Rq₂ Ur₂ Q₄) (Item Rq Rf')}
    {b b₃ b₄ : Nat} {back : Rf → Bl → Prop} {backT : Rf' → Ab → Prop}
    {u₃ : Ur₁ → Ab₁ → Prop} {u₄ : Ur₂ → Ab₂ → Prop}
    {Rel : L → List E₁ → List (Ev Bl Ab Rq (layer.PairRefusal Ab Rf') Rd Rf Q A) → Prop}
    {Rel₃ : A₀ → List E₃ → List (Ev Ab Ab₁ Rq₁ Ur₁ Rq Rf' Q₃ X₃) → Prop}
    {Rel₄ : B₀ → List E₄ → List (Ev Ab Ab₂ Rq₂ Ur₂ Rq Rf' Q₄ X₄) → Prop}
    (m : MeetsRfc lo api r rd b back (pairBack backT) Rel)
    (m₃ : MeetsRfc la a₃ r₃ rd₃ b₃ backT u₃ Rel₃) (m₄ : MeetsRfc lb a₄ r₄ rd₄ b₄ backT u₄ Rel₄)
    (p₃ : PadsNothing la (fun t => ∃ l h, Rel₃ t l h))
    (p₄ : PadsNothing lb (fun t => ∃ l h, Rel₄ t l h))
    (total : ∀ x, ∃ n, num.protocol x = ok n) (hb : b + max b₃ b₄ ≤ Usize.max)
    {s₀ s : layer.Chain L (layer.Pair A₀ B₀ Ab Ab₁ Rf' Ur₁ Rq₁ Rq Ab₂ Ur₂ Rq₂ Rq Rq₂) Bl Ab Rf
      (layer.PairRefusal Ab Rf') Rq Rd (layer.Either Ab₁ Ab₂) (layer.Either Ur₁ Ur₂)
      (layer.Either Rq₁ Rq₂) Rq (layer.Either Rq₁ Rq₂)}
    (run : Reach (chainT (pairT num lb la) lo)
      (chainApi (L := L) (Bl := Bl) (Rf := Rf) (Rd := Rd) (pairApi a₃ a₄))
      (pairBackUp u₃ u₄) s₀ s)
    (start : Rel s₀.lower [] []) (start₃ : Rel₃ s₀.upper.first [] [])
    (start₄ : Rel₄ s₀.upper.second [] []) :
    ∃ l h l₃ h₃ l₄ h₄ H, Rel s.lower l h ∧ Rel₃ s.upper.first l₃ h₃ ∧ Rel₄ s.upper.second l₄ h₄ ∧
      JoinedPair r rd r₃ rd₃ r₄ rd₄ num s.upper.first_number s.upper.second_number
        l h l₃ h₃ l₄ h₄ H := by
  have hp := pair_lawful (num := num) m₃.lawful m₄.lawful total
  have hc := chain_lawful m.lawful m.answers hp (pair_padsNothing p₃.ofRel p₄.ofRel) hb
  have ha := chain_answers m.lawful m.answers hp
    (pair_answers m₃.lawful m₄.lawful m₃.answers m₄.answers total)
  obtain ⟨-, h, H, ⟨l, rel⟩, ⟨h₃, h₄, ⟨l₃, rel₃⟩, ⟨l₄, rel₄⟩, mg⟩, lk, -⟩ :=
    hc.reach ha run (h := [])
      ⟨[], [], ⟨[], start⟩, ⟨[], [], ⟨[], start₃⟩, ⟨[], start₄⟩, .nil⟩, ⟨rfl, rfl⟩, rfl, rfl, rfl,
        rfl, rfl⟩
  exact ⟨l, h, l₃, h₃, l₄, h₄, H, rel, rel₃, rel₄, m.kept rel, m₃.kept rel₃, m₄.kept rel₄, lk, mg⟩

variable {L₂ Ab' Rq₀ Q₂ A₂ : Type}

/-- **The four-layer stack, nested right.** A link-like layer `l₁`, a
network-like layer `l₂` over it, and two transport-like layers `u₁` and
`u₂` side by side over `l₂`, each meeting its own RFC spec (with its API),
stacked as `Chain l₁ (Chain l₂ (Pair u₁ u₂))`: every state the calls bring
the stack to (arrivals, refusals of what it handed up, the transports' API
calls, sends), from layers just built, has every part's log allowed by its
own RFC spec, taking exactly what crossed its sides, read, and making
exactly what it handed over; `l₁` and `l₂` joined; `l₂` joined to the pair,
each of `u₁` and `u₂` having been offered exactly the records whose number
is its own. Adjacent layers read the refusals they exchange by one relation
on the record exchanged (`bk₁`, `pairBack bk₂`). Nothing here names a
protocol, and nothing relates two RFC specs. -/
theorem stack_reach_joined {l₁ : layer.Takes L Bl Ab Rf Ur Rq Rd}
    {l₂ : layer.Takes L₂ Ab Ab' Ur (layer.PairRefusal Ab' Rf') Rq₀ Rq}
    {u₁ : layer.Takes A₀ Ab' Ab₁ Rf' Ur₁ Rq₁ Rq₀} {u₂ : layer.Takes B₀ Ab' Ab₂ Rf' Ur₂ Rq₂ Rq₀}
    {api₁ : Api L Q A} {api₂ : Api L₂ Q₂ A₂} {a₃ : Api A₀ Q₃ X₃} {a₄ : Api B₀ Q₄ X₄}
    {num : layer.Routed Ab'}
    {r₁ : Rfc E₁ B₁ U₁ W₁ D₁}
    {rd₁ : Reading B₁ U₁ W₁ D₁ Bl (Told Ab A) (Asked Rq Ur Q) (Item Rd Rf)}
    {r₂ : Rfc E₂ B₂ U₂ W₂ D₂}
    {rd₂ : Reading B₂ U₂ W₂ D₂ Ab (Told Ab' A₂) (Asked Rq₀ (layer.PairRefusal Ab' Rf') Q₂)
      (Item Rq Ur)}
    {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
    {rd₃ : Reading B₃ U₃ W₃ D₃ Ab' (Told Ab₁ X₃) (Asked Rq₁ Ur₁ Q₃) (Item Rq₀ Rf')}
    {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
    {rd₄ : Reading B₄ U₄ W₄ D₄ Ab' (Told Ab₂ X₄) (Asked Rq₂ Ur₂ Q₄) (Item Rq₀ Rf')}
    {b₁ b₂ b₃ b₄ : Nat} {back : Rf → Bl → Prop} {bk₁ : Ur → Ab → Prop} {bk₂ : Rf' → Ab' → Prop}
    {u₃ : Ur₁ → Ab₁ → Prop} {u₄ : Ur₂ → Ab₂ → Prop}
    {Rel₁ : L → List E₁ → List (Ev Bl Ab Rq Ur Rd Rf Q A) → Prop}
    {Rel₂ : L₂ → List E₂ → List (Ev Ab Ab' Rq₀ (layer.PairRefusal Ab' Rf') Rq Ur Q₂ A₂) → Prop}
    {Rel₃ : A₀ → List E₃ → List (Ev Ab' Ab₁ Rq₁ Ur₁ Rq₀ Rf' Q₃ X₃) → Prop}
    {Rel₄ : B₀ → List E₄ → List (Ev Ab' Ab₂ Rq₂ Ur₂ Rq₀ Rf' Q₄ X₄) → Prop}
    (m₁ : MeetsRfc l₁ api₁ r₁ rd₁ b₁ back bk₁ Rel₁)
    (m₂ : MeetsRfc l₂ api₂ r₂ rd₂ b₂ bk₁ (pairBack bk₂) Rel₂)
    (m₃ : MeetsRfc u₁ a₃ r₃ rd₃ b₃ bk₂ u₃ Rel₃) (m₄ : MeetsRfc u₂ a₄ r₄ rd₄ b₄ bk₂ u₄ Rel₄)
    (p₂ : PadsNothing l₂ (fun t => ∃ l h, Rel₂ t l h))
    (p₃ : PadsNothing u₁ (fun t => ∃ l h, Rel₃ t l h))
    (p₄ : PadsNothing u₂ (fun t => ∃ l h, Rel₄ t l h))
    (total : ∀ x, ∃ n, num.protocol x = ok n) (hb : b₁ + (b₂ + max b₃ b₄) ≤ Usize.max)
    {s₀ s}
    (run : Reach (chainT (chainT (pairT num u₂ u₁) l₂) l₁)
      (chainApi (L := L) (Bl := Bl) (Rf := Rf) (Rd := Rd)
        (chainApi (L := L₂) (Bl := Ab) (Rf := Ur) (Rd := Rq) (pairApi a₃ a₄)))
      (pairBackUp u₃ u₄) s₀ s)
    (start₁ : Rel₁ s₀.lower [] []) (start₂ : Rel₂ s₀.upper.lower [] [])
    (start₃ : Rel₃ s₀.upper.upper.first [] []) (start₄ : Rel₄ s₀.upper.upper.second [] []) :
    ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
      Rel₁ s.lower g₁ h₁ ∧ Rel₂ s.upper.lower g₂ h₂ ∧ Rel₃ s.upper.upper.first g₃ h₃ ∧
      Rel₄ s.upper.upper.second g₄ h₄ ∧
      Joined r₁ rd₁ r₂ rd₂ g₁ h₁ g₂ h₂ ∧
      JoinedPair r₂ rd₂ r₃ rd₃ r₄ rd₄ num s.upper.upper.first_number s.upper.upper.second_number
        g₂ h₂ g₃ h₃ g₄ h₄ H := by
  have hp := pair_lawful (num := num) m₃.lawful m₄.lawful total
  have hap := pair_answers (num := num) m₃.lawful m₄.lawful m₃.answers m₄.answers total
  have pp := pair_padsNothing (num := num) p₃.ofRel p₄.ofRel
  have hi := chain_lawful m₂.lawful m₂.answers hp pp (by omega)
  have hai := chain_answers m₂.lawful m₂.answers hp hap
  have hc := chain_lawful m₁.lawful m₁.answers hi
    (chain_padsNothing m₂.lawful hp (by omega) p₂.ofRel pp) hb
  have ha := chain_answers m₁.lawful m₁.answers hi hai
  obtain ⟨-, h₁, hI, ⟨g₁, rel₁⟩, ⟨h₂, H, ⟨g₂, rel₂⟩, ⟨h₃, h₄, ⟨g₃, rel₃⟩, ⟨g₄, rel₄⟩, mg⟩, lk₂,
      eb, ev, ed, -, -⟩, lk₁, -⟩ :=
    hc.reach ha run (h := []) ⟨[], [], ⟨[], start₁⟩,
        ⟨[], [], ⟨[], start₂⟩, ⟨[], [], ⟨[], start₃⟩, ⟨[], start₄⟩, .nil⟩, ⟨rfl, rfl⟩, rfl, rfl,
          rfl, rfl, rfl⟩,
        ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨g₁, h₁, g₂, h₂, g₃, h₃, g₄, h₄, H, rel₁, rel₂, rel₃, rel₄,
    ⟨m₁.kept rel₁, m₂.kept rel₂, ⟨lk₁.up.trans (by rw [ev]), lk₁.down.trans (by rw [ed])⟩⟩,
    m₂.kept rel₂, m₃.kept rel₃, m₄.kept rel₄, lk₂, mg⟩

/-- **The four-layer stack as the interface builds it.** The same four
layers stacked as `Chain (Chain l₁ l₂) (Pair u₁ u₂)`, the shape
`net/src/iface.rs` builds: every state the calls bring it to (arrivals,
refusals of what it handed up, the transports' API calls, sends), from
layers just built, has every part's log allowed by its own RFC spec, taking
exactly what crossed its sides, read, and making exactly what it handed
over; `l₁` and `l₂` joined; `l₂` joined to the pair, refusals included: the
records `l₂` handed up are what was offered to the pair, what `l₂` took from
above is what the pair handed down (every unit, and every refusal: an upper
layer's, or the pair's own `Neither`, which `Chain l₁ l₂` gives to `l₂`, the
layer that handed up the record it holds), and each of `u₁` and `u₂` was
offered exactly the records whose number is its own. Nothing here names a
protocol, and nothing relates two RFC specs. -/
theorem iface_reach_joined {l₁ : layer.Takes L Bl Ab Rf Ur Rq Rd}
    {l₂ : layer.Takes L₂ Ab Ab' Ur (layer.PairRefusal Ab' Rf') Rq₀ Rq}
    {u₁ : layer.Takes A₀ Ab' Ab₁ Rf' Ur₁ Rq₁ Rq₀} {u₂ : layer.Takes B₀ Ab' Ab₂ Rf' Ur₂ Rq₂ Rq₀}
    {api₁ : Api L Q A} {api₂ : Api L₂ Q₂ A₂} {a₃ : Api A₀ Q₃ X₃} {a₄ : Api B₀ Q₄ X₄}
    {num : layer.Routed Ab'}
    {r₁ : Rfc E₁ B₁ U₁ W₁ D₁}
    {rd₁ : Reading B₁ U₁ W₁ D₁ Bl (Told Ab A) (Asked Rq Ur Q) (Item Rd Rf)}
    {r₂ : Rfc E₂ B₂ U₂ W₂ D₂}
    {rd₂ : Reading B₂ U₂ W₂ D₂ Ab (Told Ab' A₂) (Asked Rq₀ (layer.PairRefusal Ab' Rf') Q₂)
      (Item Rq Ur)}
    {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
    {rd₃ : Reading B₃ U₃ W₃ D₃ Ab' (Told Ab₁ X₃) (Asked Rq₁ Ur₁ Q₃) (Item Rq₀ Rf')}
    {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
    {rd₄ : Reading B₄ U₄ W₄ D₄ Ab' (Told Ab₂ X₄) (Asked Rq₂ Ur₂ Q₄) (Item Rq₀ Rf')}
    {b₁ b₂ b₃ b₄ : Nat} {back : Rf → Bl → Prop} {bk₁ : Ur → Ab → Prop} {bk₂ : Rf' → Ab' → Prop}
    {u₃ : Ur₁ → Ab₁ → Prop} {u₄ : Ur₂ → Ab₂ → Prop}
    {Rel₁ : L → List E₁ → List (Ev Bl Ab Rq Ur Rd Rf Q A) → Prop}
    {Rel₂ : L₂ → List E₂ → List (Ev Ab Ab' Rq₀ (layer.PairRefusal Ab' Rf') Rq Ur Q₂ A₂) → Prop}
    {Rel₃ : A₀ → List E₃ → List (Ev Ab' Ab₁ Rq₁ Ur₁ Rq₀ Rf' Q₃ X₃) → Prop}
    {Rel₄ : B₀ → List E₄ → List (Ev Ab' Ab₂ Rq₂ Ur₂ Rq₀ Rf' Q₄ X₄) → Prop}
    (m₁ : MeetsRfc l₁ api₁ r₁ rd₁ b₁ back bk₁ Rel₁)
    (m₂ : MeetsRfc l₂ api₂ r₂ rd₂ b₂ bk₁ (pairBack bk₂) Rel₂)
    (m₃ : MeetsRfc u₁ a₃ r₃ rd₃ b₃ bk₂ u₃ Rel₃) (m₄ : MeetsRfc u₂ a₄ r₄ rd₄ b₄ bk₂ u₄ Rel₄)
    (p₂ : PadsNothing l₂ (fun t => ∃ l h, Rel₂ t l h))
    (p₃ : PadsNothing u₁ (fun t => ∃ l h, Rel₃ t l h))
    (p₄ : PadsNothing u₂ (fun t => ∃ l h, Rel₄ t l h))
    (total : ∀ x, ∃ n, num.protocol x = ok n) (hb : b₁ + b₂ + max b₃ b₄ ≤ Usize.max)
    {s₀ s}
    (run : Reach (chainT (pairT num u₂ u₁) (chainT l₂ l₁))
      (chainApi (L := layer.Chain L L₂ Bl Ab Rf Ur Rq Rd Ab' (layer.PairRefusal Ab' Rf') Rq₀ Rq
        Rq₀) (Bl := Bl) (Rf := Rf) (Rd := Rd) (pairApi a₃ a₄))
      (pairBackUp u₃ u₄) s₀ s)
    (start₁ : Rel₁ s₀.lower.lower [] []) (start₂ : Rel₂ s₀.lower.upper [] [])
    (start₃ : Rel₃ s₀.upper.first [] []) (start₄ : Rel₄ s₀.upper.second [] []) :
    ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
      Rel₁ s.lower.lower g₁ h₁ ∧ Rel₂ s.lower.upper g₂ h₂ ∧ Rel₃ s.upper.first g₃ h₃ ∧
      Rel₄ s.upper.second g₄ h₄ ∧
      Joined r₁ rd₁ r₂ rd₂ g₁ h₁ g₂ h₂ ∧
      JoinedPair r₂ rd₂ r₃ rd₃ r₄ rd₄ num s.upper.first_number s.upper.second_number
        g₂ h₂ g₃ h₃ g₄ h₄ H := by
  have hC := chain_lawful m₁.lawful m₁.answers m₂.lawful p₂.ofRel (by omega)
  have haC := chain_answers m₁.lawful m₁.answers m₂.lawful m₂.answers
  have hP := pair_lawful (num := num) m₃.lawful m₄.lawful total
  have haP := pair_answers (num := num) m₃.lawful m₄.lawful m₃.answers m₄.answers total
  have hc := chain_lawful hC haC hP (pair_padsNothing p₃.ofRel p₄.ofRel) hb
  have ha := chain_answers hC haC hP haP
  obtain ⟨-, hC', H, ⟨h₁, h₂, ⟨g₁, rel₁⟩, ⟨g₂, rel₂⟩, lk₁, -, -, -, eu, ea⟩,
      ⟨h₃, h₄, ⟨g₃, rel₃⟩, ⟨g₄, rel₄⟩, mg⟩, lk, -⟩ :=
    hc.reach ha run (h := []) ⟨[], [], ⟨[], [], ⟨[], start₁⟩, ⟨[], start₂⟩, ⟨rfl, rfl⟩, rfl, rfl,
        rfl, rfl, rfl⟩, ⟨[], [], ⟨[], start₃⟩, ⟨[], start₄⟩, .nil⟩, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl,
        rfl⟩
  exact ⟨g₁, h₁, g₂, h₂, g₃, h₃, g₄, h₄, H, rel₁, rel₂, rel₃, rel₄,
    ⟨m₁.kept rel₁, m₂.kept rel₂, lk₁⟩,
    ⟨m₂.kept rel₂, m₃.kept rel₃, m₄.kept rel₄, ⟨eu.symm.trans lk.up, ea.symm.trans lk.down⟩, mg⟩⟩

end Whole

#print axioms MeetsRfc.lawful
#print axioms MeetsRfc.answers
#print axioms chain_lawful
#print axioms chain_answers
#print axioms pair_lawful
#print axioms pair_answers
#print axioms Merge.arrivals_first
#print axioms Merge.arrivals_second
#print axioms Lawful.reach
#print axioms Joined.rfc
#print axioms chain_reach_joined
#print axioms chain_pair_reach_joined
#print axioms stack_reach_joined
#print axioms iface_reach_joined

end Calls
end Machines
