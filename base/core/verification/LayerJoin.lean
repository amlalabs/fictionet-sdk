module
public import FictionetCore
public import LayerRfc
public import LayerDeferred
@[expose] public section

/-! # Layers of calls joined: `Chain` and `Pair`

`LayerRfc.lean` says what it is for one layer of calls to meet its RFC
spec (`Calls.MeetsRfc`). This file joins layers by the translated `Chain`
and `Pair` of `base/core/src/layer.rs`, with nothing about any named pair of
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

/-- What crosses the stack's two outer sides: frames below and down, the
transports' records, units, refusals, API calls and answers above and up. -/
abbrev StackEv (Bl Ab₁ Ab₂ Rq₁ Rq₂ Ur₁ Ur₂ Rd Rf Q₃ X₃ Q₄ X₄ N : Type) : Type :=
  Ev Bl (layer.Either Ab₁ Ab₂) (layer.Either Rq₁ Rq₂) (layer.Either Ur₁ Ur₂) Rd Rf
    (layer.Either Q₃ Q₄) (layer.Either X₃ X₄) N

/-! ## What the joins need of a part -/

section Contract

variable {S Bl Ab Rq Rd Rf Ur Q A N K : Type}

/-- After `arrive` answered `Held`, from a state `Inv` relates to what
crossed `h`: letting the unit go keeps `Inv` with nothing crossing; the
record `held` gives, handed up, keeps it with the record handed; refused by
a refusal that holds it (`backUp`), keeps it with the refusal taken. -/
structure HeldOn (m : layer.Takes S Bl Ab Rf Ur Rq Rd N K) (backUp : Ur → Ab → Prop)
    (Inv : S → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop) (s : S)
    (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) (now : U64) : Prop where
  drop : ∃ s', m.HoldsInst.release s now none = ok s' ∧ Inv s' (h ++ [.released])
  held : ∃ o, m.held s = ok o ∧ ∀ x, o = some x →
    (∃ s', m.HoldsInst.release s now none = ok s' ∧ Inv s' (h ++ [.up (.record x)])) ∧
    ∀ why, backUp why x → ∃ k, m.held_refused s why = ok k ∧
      ∃ s', m.HoldsInst.release s now (some k) = ok s' ∧
        Inv s' (h ++ [.up (.record x), .above (.refusal why)])

/-- Every call of `m` and its API returns, and from a state `Inv` relates
to what crossed `h`, it brings the layer to a state `Inv` relates to `h`
grown by what the call passed; a record from below is taken, or left only
with the answer `Done`; a unit the layer holds (`Held`) goes on as
`HeldOn` says; a refusal holds the record refused; lengths answered are at
most `bound`. A chain's arrival may also log records its join let go
(`Ev.lost`); a single layer's logs none. A join's `prepare` may defer one
of its parts' outputs inside (`inside s now`: the layer below the upper part
answered `Later` and the join called that part's `deferred`); it then logs
that part's deferral at `now`, and only then (`GrownOnly`). A single layer
defers nothing inside (`inside` is `False`) and logs none. -/
structure Lawful (m : layer.Takes S Bl Ab Rf Ur Rq Rd N K) (api : Api S Q A) (bound : Nat)
    (back : Rf → Bl → Prop) (backUp : Ur → Ab → Prop)
    (Inv : S → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop)
    (sized : Rq → Nat → Prop := fun _ _ => True)
    (sizedDown : Rd → Nat → Prop := fun _ _ => True)
    (okT : U64 → Prop := fun _ => True) (inside : S → U64 → Prop := fun _ _ => False) : Prop where
  arrive : ∀ {s h} (now : U64), okT now → ∀ (b : Bl), Inv s h →
    ∃ a s', m.arrive s now b = ok (a, s') ∧ Hands back b a ∧
      ((∃ ls : List (Told Ab A N),
          (a ≠ .Held → Inv s' (h ++ .below b :: answer a ++ ls.map Ev.lost)) ∧
          (a = .Held → HeldOn m backUp Inv s' (h ++ .below b :: answer a ++ ls.map Ev.lost) now)) ∨
        (a = .Done ∧ Inv s' (h ++ [.offered b])))
  pull : ∀ {s h} (now : U64), okT now → Inv s h →
    ∃ p s', m.pull s now = ok (p, s') ∧ Inv s' (h ++ pulled p)
  call : ∀ {s h} (now : U64), okT now → ∀ (q : Q), api.admits s q → Inv s h →
    ∃ x s', api.call s now q = ok (x, s') ∧ Inv s' (h ++ [.above (.call q), .up (.answer x)])
  header : ∀ {s h} (rq : Rq), Inv s h → ∃ o, m.LayerInst.header s rq = ok o ∧
    (∀ hd, o = .Now hd → hd.len.val ≤ bound ∧ hd.least.val ≤ bound ∧
      (∀ (now : U64), okT now → ∀ (out : Slice U8), hd.len.val ≤ out.length →
        sized rq (out.length - hd.len.val) →
        ∃ s' out', m.LayerInst.wrap s now rq out = ok (s', out') ∧ out'.length = out.length ∧
          out'.val.drop hd.len.val = out.val.drop hd.len.val ∧
          sizedDown hd.requested (pad hd.least.val out'.val).length ∧
          Inv s' (h ++ [.above (.unit rq (out.val.drop hd.len.val)),
            .down (.unit hd.requested (pad hd.least.val out'.val))])) ∧
      ∀ (now : U64), okT now → ∀ f : N, Inv s (h ++ [.above (.request rq),
        .down (.request hd.requested), .unsent f, .up (.never f)])) ∧
    ∀ f, o = .Never f → ∀ (now : U64), okT now →
      Inv s (h ++ [.above (.request rq), .up (.never f)])
  want : ∀ {s h} (now : U64), okT now → ∀ (rq : Rq), Inv s h →
    ∃ s', m.LayerInst.want s now rq = ok s' ∧ Inv s' h
  prepare : ∀ {s h} (now : U64), okT now → Inv s h → ∃ o s' h',
    m.LayerInst.prepare s now = ok (o, s') ∧ GrownOnly (inside s now) (callTime now) h h' ∧ Inv s' h' ∧
    ∀ hd, o = some hd → hd.len.val ≤ bound ∧ sizedDown hd.requested hd.len.val ∧
      (∀ out : Slice U8, out.length = hd.len.val →
        ∃ s'' out', m.LayerInst.emit s' now out = ok (s'', out') ∧ out'.length = hd.len.val ∧
          Inv s'' (h' ++ [.down (.unit hd.requested out'.val)])) ∧
      (∀ f : N, ∃ s'', m.LayerInst.unsent s' now f = ok s'' ∧
        Inv s'' (h' ++ [.down (.request hd.requested), .unsent f])) ∧
      (∃ s'', m.LayerInst.deferred s' now = ok s'' ∧ Inv s'' (h' ++ [.deferred (callTime now)]))
  unblocked : ∀ {s h}, Inv s h → ∃ s', m.LayerInst.unblocked s = ok s' ∧ Inv s' h
  wake : ∀ {s h}, Inv s h → ∃ w, m.LayerInst.wake s = ok w

/-- Right after an arrival `m` handed up, a refusal from above that holds
the record handed up (`backUp`) returns and is taken as an input from
above. -/
structure Answers (m : layer.Takes S Bl Ab Rf Ur Rq Rd N K) (backUp : Ur → Ab → Prop)
    (Inv : S → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop)
    (okT : U64 → Prop := fun _ => True) : Prop where
  refused : ∀ {s h s'} (now : U64), okT now → ∀ (b : Bl) (x : Ab) (why : Ur),
    Inv s h → m.arrive s now b = ok (.Up x, s') → backUp why x →
    ∃ s'', m.refused s' now why = ok s'' ∧
      Inv s'' (h ++ [.below b, .up (.record x), .above (.refusal why)])
  pulled : ∀ {s h s'} (now : U64), okT now → ∀ (x : Ab) (why : Ur),
    Inv s h → m.pull s now = ok (.Up x, s') → backUp why x →
    ∃ s'', m.refused s' now why = ok s'' ∧
      Inv s'' (h ++ [.up (.record x), .above (.refusal why)])

variable {E B U W D : Type} {m : layer.Takes S Bl Ab Rf Ur Rq Rd N K} {api : Api S Q A}
  {r : Rfc E B U W D} {rd : Reading B U W D (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)}
  {bound : Nat} {back : Rf → Bl → Prop} {backUp : Ur → Ab → Prop}
  {Rel : S → List E → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
  {sized : Rq → Nat → Prop} {sizedDown : Rd → Nat → Prop} {okT : U64 → Prop}

/-- `HeldThen` of the form gives `HeldOn` on the states related to some
log. -/
theorem HeldThen.on {s : S} {l : List E} {h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} {now : U64}
    (k : HeldThen m r backUp Rel s l h now) :
    HeldOn m backUp (fun s h => ∃ l, Rel s l h) s h now where
  drop := by
    obtain ⟨s', es, e, r', -⟩ := k.drop
    exact ⟨s', e, _, r'⟩
  held := by
    obtain ⟨o, e, ko⟩ := k.held
    refine ⟨o, e, fun x hx => ?_⟩
    obtain ⟨⟨s', es, e', r', -⟩, kr⟩ := ko x hx
    refine ⟨⟨s', e', _, r'⟩, fun why hw => ?_⟩
    obtain ⟨k', ek, s'', es', er, r'', -⟩ := kr why hw
    exact ⟨k', ek, s'', er, _, r''⟩

/-- A layer that meets its RFC spec is lawful on the states related to
some log. -/
theorem MeetsRfc.lawful (hm : MeetsRfc m api r rd bound back backUp Rel sized sizedDown) :
    Lawful m api bound back backUp (fun s h => ∃ l, Rel s l h) sized sizedDown where
  arrive := by
    rintro s h now - b ⟨l, rel⟩
    obtain ⟨a, s', e, hb, k⟩ := hm.arrive now b rel
    refine ⟨a, s', e, hb, ?_⟩
    rcases k with ⟨es, r', -, -, hk, -⟩ | ⟨da, -, -, es, r', -⟩
    · refine Or.inl ⟨[], fun hne => ⟨_, by simpa using r' hne⟩, fun ha => ?_⟩
      have := (hk ha).on
      subst ha
      simpa [answer] using this
    · exact Or.inr ⟨da, _, r'⟩
  pull := by
    rintro s h now - ⟨l, rel⟩
    obtain ⟨p, s', es, e, r', -⟩ := hm.pull now rel
    exact ⟨p, s', e, _, r'⟩
  call := by
    rintro s h now - q ha ⟨l, rel⟩
    obtain ⟨x, s', es, e, r', -⟩ := hm.call now q ha rel
    exact ⟨x, s', e, _, r'⟩
  header := by
    rintro s h rq ⟨l, rel⟩
    obtain ⟨o, e, k, -, kn⟩ := hm.header rq rel
    refine ⟨o, e, fun hd ho => ?_, fun f ho now _ => ?_⟩
    · obtain ⟨bd, bl, k, ku⟩ := k hd ho
      refine ⟨bd, bl, fun now _ out hl hsz => ?_, fun now _ f => ?_⟩
      · obtain ⟨s', out', es, ew, l', d', sd', r', -⟩ := k now out hl hsz
        exact ⟨s', out', ew, l', d', sd', _, r'⟩
      · obtain ⟨es, r', -⟩ := ku now f
        exact ⟨_, r'⟩
    · obtain ⟨es, r', -⟩ := kn f ho now
      exact ⟨_, r'⟩
  want := by
    rintro s h now - rq ⟨l, rel⟩
    obtain ⟨s', es, e, r', -⟩ := hm.want now rq rel
    exact ⟨s', e, _, r'⟩
  prepare := by
    rintro s h now - ⟨l, rel⟩
    obtain ⟨o, s', es, e, r', -, k, -⟩ := hm.prepare now rel
    refine ⟨o, s', h, e, .refl h, ⟨_, r'⟩, fun hd ho => ?_⟩
    obtain ⟨bd, sd, -, k, ku, kd⟩ := k hd ho
    refine ⟨bd, sd, fun out hl => ?_, fun f => ?_, ?_⟩
    · obtain ⟨s'', out', es', ee, l', r'', -⟩ := k out hl
      exact ⟨s'', out', ee, l', _, r''⟩
    · obtain ⟨s'', es', eu, r'', -⟩ := ku f
      exact ⟨s'', eu, _, r''⟩
    · obtain ⟨s'', es', ed, ⟨r'', -⟩, -⟩ := kd
      exact ⟨s'', ed, _, r''⟩
  unblocked := by
    rintro s h ⟨l, rel⟩
    obtain ⟨s', e, r'⟩ := hm.unblocked rel
    exact ⟨s', e, l, r'⟩
  wake := by
    rintro s h ⟨l, rel⟩
    obtain ⟨w, e, -⟩ := hm.wake rel
    exact ⟨w, e⟩

/-- A layer that meets its RFC spec takes a refusal of what it handed up. -/
theorem MeetsRfc.answers (hm : MeetsRfc m api r rd bound back backUp Rel sized sizedDown) :
    Answers m backUp (fun s h => ∃ l, Rel s l h) where
  refused := by
    rintro s h s' now - b x why ⟨l, rel⟩ ea hb
    obtain ⟨a, s₁, e, -, k⟩ := hm.arrive now b rel
    rw [ea] at e
    simp only [ok.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    rcases k with ⟨es, -, -, -, -, k⟩ | ⟨c, -⟩
    · obtain ⟨s'', es', er, r'', -⟩ := k x rfl why hb
      exact ⟨s'', er, _, by simpa [answer] using r''⟩
    · cases c
  pulled := by
    rintro s h s' now - x why ⟨l, rel⟩ ep hb
    obtain ⟨p, s₁, es, e, -, -, -, k⟩ := hm.pull now rel
    rw [ep] at e
    simp only [ok.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    obtain ⟨s'', es', er, r'', -⟩ := k x rfl why hb
    exact ⟨s'', er, _, r''⟩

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

variable {L U Bl Ab Ab' Rq Rq' Rd Rf Ur Ur' Q A Q' A' N KL KU : Type}

/-- The translated `Chain` of a lower and an upper layer, as a layer: the
upper layer's `Layer` is its own. -/
abbrev chainT (up : layer.Takes U Ab Ab' Ur Ur' Rq' Rq N KU) (lo : layer.Takes L Bl Ab Rf Ur Rq Rd N KL) :
    layer.Takes (layer.Chain L U Bl Ab Rf Ur Rq Rd N KL Ab' Ur' Rq' Rq N KU Rq') Bl Ab' Rf Ur' Rq' Rd N KU :=
  layer.Chain.Insts.Fictionet_coreLayerTakes up.LayerInst lo up

/-- A chain's API is its upper layer's: a call goes to the upper layer. -/
def chainApi (api : Api U Q' A') :
    Api (layer.Chain L U Bl Ab Rf Ur Rq Rd N KL Ab' Ur' Rq' Rq N KU Rq') Q' A' where
  call s now q := do
    let (x, u) ← api.call s.upper now q
    ok (x, { s with upper := u })
  admits s q := api.admits s.upper q

/-- Two parts joined by calls: the records the lower layer handed up are
what was offered to the upper layer from below, taken or not, and what the
lower layer took from above is what the upper layer handed down, refusals
included. -/
structure Linked (h₁ : List (Ev Bl Ab Rq Ur Rd Rf Q A N))
    (h₂ : List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N)) : Prop where
  up : ups h₁ = (came h₂).map Took.told
  down : aboves h₁ = (downs h₂).map Item.asked

/-- Every deferral either part of a join logged is in what crossed the
join: the lower part's (`lower`) and the upper part's (`upper`). -/
structure KeepsDeferrals {Bl₁ Ab₁ Rq₁ Ur₁ Rd₁ Rf₁ Q₁ A₁ N₁ Bl₂ Ab₂ Rq₂ Ur₂ Rd₂ Rf₂ Q₂ A₂ N₂
    Bl Ab Rq Ur Rd Rf Q A N : Type}
    (h₁ : List (Ev Bl₁ Ab₁ Rq₁ Ur₁ Rd₁ Rf₁ Q₁ A₁ N₁)) (h₂ : List (Ev Bl₂ Ab₂ Rq₂ Ur₂ Rd₂ Rf₂ Q₂ A₂ N₂))
    (H : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) : Prop where
  lower : deferreds h₁ ⊆ deferreds H
  upper : deferreds h₂ ⊆ deferreds H

@[simp] theorem keepsDeferrals_iff {Bl₁ Ab₁ Rq₁ Ur₁ Rd₁ Rf₁ Q₁ A₁ N₁ Bl₂ Ab₂ Rq₂ Ur₂ Rd₂ Rf₂ Q₂ A₂ N₂
    Bl Ab Rq Ur Rd Rf Q A N : Type}
    {h₁ : List (Ev Bl₁ Ab₁ Rq₁ Ur₁ Rd₁ Rf₁ Q₁ A₁ N₁)} {h₂ : List (Ev Bl₂ Ab₂ Rq₂ Ur₂ Rd₂ Rf₂ Q₂ A₂ N₂)}
    {H : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} :
    KeepsDeferrals h₁ h₂ H ↔ deferreds h₁ ⊆ deferreds H ∧ deferreds h₂ ⊆ deferreds H :=
  ⟨fun k => ⟨k.lower, k.upper⟩, fun ⟨a, b⟩ => ⟨a, b⟩⟩

/-- A chain's state: each part keeps its own invariant, the two are linked,
and what crossed the chain's sides is what crossed the lower layer's below
and down sides and the upper layer's up and above sides. A record is lost
(`Ev.lost`) only when the lower layer can hold a reassembled unit (`Held`)
and the upper layer can answer an arrival with `Up`. Every deferral either
part logged is in what crossed the chain (`deferreds`): a deferral the join
makes inside is logged there too. -/
abbrev ChainInv (lo : layer.Takes L Bl Ab Rf Ur Rq Rd N KL)
    (up : layer.Takes U Ab Ab' Ur Ur' Rq' Rq N KU)
    (I₁ : L → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop)
    (I₂ : U → List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N) → Prop)
    (s : layer.Chain L U Bl Ab Rf Ur Rq Rd N KL Ab' Ur' Rq' Rq N KU Rq')
    (H : List (Ev Bl Ab' Rq' Ur' Rd Rf Q' A' N)) : Prop :=
  ∃ h₁ h₂, I₁ s.lower h₁ ∧ I₂ s.upper h₂ ∧ Linked h₁ h₂ ∧
    belows H = belows h₁ ∧ came H = came h₁ ∧ downs H = downs h₁ ∧
    outs H = ups h₂ ∧ aboves H = aboves h₂ ∧
    (losts H = [] ∨
      ((∃ t now b t', lo.arrive t now b = ok (.Held, t')) ∧
       (∃ t now b y t', up.arrive t now b = ok (.Up y, t')))) ∧
    KeepsDeferrals h₁ h₂ H

/-- A chain's `prepare` at `now` defers inside (`prepare_through`): its
lower layer does so in its own `prepare` (`dL`); or, the lower layer having
no output of its own, the upper layer does so in its own (`dU`), or offers
an output for which the lower layer's `header` answers `Later` (the chain
calls the upper layer's `deferred`), or `Never` and the lower layer's
`prepare` after it defers inside. -/
def ChainInside (lo : layer.Takes L Bl Ab Rf Ur Rq Rd N KL)
    (up : layer.Takes U Ab Ab' Ur Ur' Rq' Rq N KU) (dL : L → U64 → Prop) (dU : U → U64 → Prop)
    (s : layer.Chain L U Bl Ab Rf Ur Rq Rd N KL Ab' Ur' Rq' Rq N KU Rq') (now : U64) : Prop :=
  dL s.lower now ∨ ∃ l₁, lo.LayerInst.prepare s.lower now = ok (none, l₁) ∧
    (dU s.upper now ∨ ∃ hd u₁, up.LayerInst.prepare s.upper now = ok (some hd, u₁) ∧
      (lo.LayerInst.header l₁ hd.requested = ok .Later ∨
        ∃ f, lo.LayerInst.header l₁ hd.requested = ok (.Never f) ∧ dL l₁ now))

variable {lo : layer.Takes L Bl Ab Rf Ur Rq Rd N KL} {up : layer.Takes U Ab Ab' Ur Ur' Rq' Rq N KU}
  {api₁ : Api L Q A} {api₂ : Api U Q' A'} {b₁ b₂ : Nat} {back : Rf → Bl → Prop}
  {backM : Ur → Ab → Prop} {backU : Ur' → Ab' → Prop}
  {I₁ : L → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
  {I₂ : U → List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N) → Prop}
  {szU : Rq' → Nat → Prop} {szM : Rq → Nat → Prop} {szD : Rd → Nat → Prop} {okT : U64 → Prop}
  {dL : L → U64 → Prop} {dU : U → U64 → Prop}

/-- A unit the upper layer of a chain holds is the chain's: `Chain`'s
`held`, `held_refused` and `release` are the upper layer's. -/
theorem chain_heldOn {s : layer.Chain L U Bl Ab Rf Ur Rq Rd N KL Ab' Ur' Rq' Rq N KU Rq'}
    {H : List (Ev Bl Ab' Rq' Ur' Rd Rf Q' A' N)} {h₁ : List (Ev Bl Ab Rq Ur Rd Rf Q A N)}
    {h₂ : List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N)} {now : U64}
    (i₁ : I₁ s.lower h₁) (lk : Linked h₁ h₂)
    (eb : belows H = belows h₁) (ev : came H = came h₁) (ed : downs H = downs h₁)
    (eu : outs H = ups h₂) (ea : aboves H = aboves h₂)
    (eh : losts H = [] ∨
      ((∃ t now b t', lo.arrive t now b = ok (.Held, t')) ∧
       (∃ t now b y t', up.arrive t now b = ok (.Up y, t'))))
    (dk : KeepsDeferrals h₁ h₂ H)
    (k₂ : HeldOn up backU I₂ s.upper h₂ now) :
    HeldOn (chainT up lo) backU (ChainInv lo up I₁ I₂) s H now where
  drop := by
    obtain ⟨u', er, j₂⟩ := k₂.drop
    refine ⟨{ s with upper := u' }, by
      simp [layer.Chain.Insts.Fictionet_coreLayerHolds.release, er], _, _, i₁, j₂, ⟨?_, ?_⟩,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp [dk.lower, dk.upper, lk.up, lk.down, eb, ev, ed, eu, ea, eh]
  held := by
    obtain ⟨o, eo, ko⟩ := k₂.held
    refine ⟨o, by simp [layer.Chain.Insts.Fictionet_coreLayerTakes.held, eo], fun x hx => ?_⟩
    obtain ⟨⟨u', er, j₂⟩, kr⟩ := ko x hx
    refine ⟨⟨{ s with upper := u' }, by
      simp [layer.Chain.Insts.Fictionet_coreLayerHolds.release, er], _, _, i₁, j₂,
      ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun why hw => ?_⟩
    rotate_left 10
    · obtain ⟨k, ek, u'', er', j₂'⟩ := kr why hw
      refine ⟨k, by simp [layer.Chain.Insts.Fictionet_coreLayerTakes.held_refused, ek],
        { s with upper := u'' }, by simp [layer.Chain.Insts.Fictionet_coreLayerHolds.release, er'],
        _, _, i₁, j₂', ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals simp [dk.lower, dk.upper, lk.up, lk.down, eb, ev, ed, eu, ea, eh]
    all_goals simp [dk.lower, dk.upper, lk.up, lk.down, eb, ev, ed, eu, ea, eh]

/-- The unit the lower layer of a chain holds, handed to the upper layer by
`held_through`: the chain's invariant holds after it, with the arrival taken
and every record the upper layer handed up from that unit let go (`lost`). -/
theorem chain_held (hu : Lawful up api₂ b₂ backM backU I₂ szU szM okT dU)
    {s : layer.Chain L U Bl Ab Rf Ur Rq Rd N KL Ab' Ur' Rq' Rq N KU Rq'}
    {H : List (Ev Bl Ab' Rq' Ur' Rd Rf Q' A' N)} {h₁ : List (Ev Bl Ab Rq Ur Rd Rf Q A N)}
    {h₂ : List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N)} {s₁ : L} (now : U64) (hok : okT now) (b : Bl)
    (i₂ : I₂ s.upper h₂) (lk : Linked h₁ h₂)
    (eb : belows H = belows h₁) (ev : came H = came h₁) (ed : downs H = downs h₁)
    (eu : outs H = ups h₂) (ea : aboves H = aboves h₂)
    (eh : losts H = [] ∨
      ((∃ t now b t', lo.arrive t now b = ok (.Held, t')) ∧
       (∃ t now b y t', up.arrive t now b = ok (.Up y, t'))))
    (dk : KeepsDeferrals h₁ h₂ H)
    (ls₁ : List (Told Ab A N)) (canHold : ∃ t now b t', lo.arrive t now b = ok (.Held, t'))
    (k₁ : HeldOn lo backM I₁ s₁ (h₁ ++ .below b :: answer .Held ++ ls₁.map Ev.lost) now) :
    ∃ l' u', layer.held_through lo up s₁ s.upper now = ok (l', u') ∧
      ∃ ls : List (Told Ab' A' N), ChainInv lo up I₁ I₂
        ({ s with lower := l', upper := u' } :
          layer.Chain L U Bl Ab Rf Ur Rq Rd N KL Ab' Ur' Rq' Rq N KU Rq')
        (H ++ [.below b] ++ ls.map Ev.lost) := by
  obtain ⟨o, eo, ko⟩ := k₁.held
  cases o with
  | none =>
    obtain ⟨s₁', er, j₁⟩ := k₁.drop
    refine ⟨s₁', s.upper, ?_, [], _, h₂, j₁, i₂, ⟨?_, ?_⟩,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [layer.held_through, eo, er]
    all_goals simp [dk.lower, dk.upper, answer, lk.up, lk.down, eb, ev, ed, eu, ea, eh]
  | some x =>
    obtain ⟨⟨s₁', er, j₁⟩, kr⟩ := ko x rfl
    obtain ⟨a₂, s₂, e₂, hb₂, j₂⟩ := hu.arrive now hok x i₂
    rcases j₂ with ⟨ls₂, j₂, hk₂⟩ | ⟨rfl, j₂⟩
    · cases a₂ with
      | Done =>
        refine ⟨s₁', s₂, ?_, [], _, _, j₁, j₂ (by intro c; cases c), ⟨?_, ?_⟩,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [layer.held_through, eo, e₂, er]
        all_goals simp [dk.lower, dk.upper, answer, lk.up, lk.down, eb, ev, ed, eu, ea, eh]
      | Up y =>
        have canUp : ∃ t now b y t', up.arrive t now b = ok (.Up y, t') :=
          ⟨s.upper, now, x, y, s₂, e₂⟩
        refine ⟨s₁', s₂, ?_, [Told.record y], _, _, j₁, j₂ (by intro c; cases c),
          ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [layer.held_through, eo, e₂, er]
        all_goals simp [dk.lower, dk.upper, answer, lk.up, lk.down, eb, ev, ed, eu, ea, canHold, canUp]
      | Held =>
        obtain ⟨s₂', er₂, j₂'⟩ := (hk₂ rfl).drop
        refine ⟨s₁', s₂', ?_, [], _, _, j₁, j₂', ⟨?_, ?_⟩,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [layer.held_through, eo, e₂, er₂, er]
        all_goals simp [dk.lower, dk.upper, answer, lk.up, lk.down, eb, ev, ed, eu, ea, eh]
      | Refused why =>
        obtain ⟨kk, ek, s₁'', er', j₁'⟩ := kr why hb₂
        refine ⟨s₁'', s₂, ?_, [], _, _, j₁', j₂ (by intro c; cases c), ⟨?_, ?_⟩,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [layer.held_through, eo, e₂, ek, er']
        all_goals simp [dk.lower, dk.upper, answer, Item.asked, lk.up, lk.down, eb, ev, ed, eu, ea, eh]
    · refine ⟨s₁', s₂, ?_, [], _, _, j₁, j₂, ⟨?_, ?_⟩,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [layer.held_through, eo, e₂, er]
      all_goals simp [dk.lower, dk.upper, answer, lk.up, lk.down, eb, ev, ed, eu, ea, eh]

theorem chain_arrive (hl : Lawful lo api₁ b₁ back backM I₁ szM szD okT dL) (ha : Answers lo backM I₁ okT)
    (hu : Lawful up api₂ b₂ backM backU I₂ szU szM okT dU)
    {s : layer.Chain L U Bl Ab Rf Ur Rq Rd N KL Ab' Ur' Rq' Rq N KU Rq'}
    {H : List (Ev Bl Ab' Rq' Ur' Rd Rf Q' A' N)} (now : U64) (hok : okT now) (b : Bl)
    (inv : ChainInv lo up I₁ I₂ s H) :
    ∃ a s', (chainT up lo).arrive s now b = ok (a, s') ∧ Hands back b a ∧
      ((∃ ls : List (Told Ab' A' N),
          (a ≠ .Held → ChainInv lo up I₁ I₂ s' (H ++ .below b :: answer a ++ ls.map Ev.lost)) ∧
          (a = .Held → HeldOn (chainT up lo) backU (ChainInv lo up I₁ I₂) s'
            (H ++ .below b :: answer a ++ ls.map Ev.lost) now)) ∨
        (a = .Done ∧ ChainInv lo up I₁ I₂ s' (H ++ [.offered b]))) := by
  obtain ⟨h₁, h₂, i₁, i₂, lk, eb, ev, ed, eu, ea, eh, dk⟩ := inv
  obtain ⟨a₁, s₁, e₁, hb₁, j₁⟩ := hl.arrive now hok b i₁
  rcases j₁ with ⟨ls₁, j₁, hk₁⟩ | ⟨rfl, j₁⟩
  · cases a₁ with
    | Done =>
      obtain ⟨u', eu', i₂'⟩ := hu.unblocked i₂
      refine ⟨.Done, { s with lower := s₁, upper := u' }, ?_, trivial, Or.inl ⟨[], fun _ => ⟨_, h₂, j₁ (by intro c; cases c), i₂',
        ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun h => by cases h⟩⟩
      · simp [layer.Chain.Insts.Fictionet_coreLayerTakes.arrive, layer.arrive_through, e₁, eu']
      all_goals simp [dk.lower, dk.upper, answer, lk.up, lk.down, eb, ev, ed, eu, ea, eh]
    | Refused f =>
      refine ⟨.Refused f, { s with lower := s₁ }, ?_, hb₁, Or.inl ⟨[], fun _ => ⟨_, h₂, j₁ (by intro c; cases c), i₂,
        ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun h => by cases h⟩⟩
      · simp [layer.Chain.Insts.Fictionet_coreLayerTakes.arrive, layer.arrive_through, e₁]
      all_goals simp [dk.lower, dk.upper, answer, lk.up, lk.down, eb, ev, ed, eu, ea, eh]
    | Held =>
      obtain ⟨l', u', eht, ls, inv'⟩ := chain_held hu now hok b i₂ lk eb ev ed eu ea eh dk ls₁
        ⟨_, _, _, _, e₁⟩ (hk₁ rfl)
      refine ⟨.Done, { s with lower := l', upper := u' }, ?_, trivial,
        Or.inl ⟨ls, fun _ => by simpa [answer] using inv', fun h => by cases h⟩⟩
      simp [layer.Chain.Insts.Fictionet_coreLayerTakes.arrive, layer.arrive_through, e₁, eht]
    | Up x =>
      have j₁ := j₁ (by intro c; cases c)
      obtain ⟨a₂, s₂, e₂, hb₂, j₂⟩ := hu.arrive now hok x i₂
      rcases j₂ with ⟨ls₂, j₂, hk₂⟩ | ⟨rfl, j₂⟩
      · cases a₂ with
        | Done =>
          refine ⟨.Done, { s with lower := s₁, upper := s₂ }, ?_, trivial, Or.inl ⟨[], fun _ => ⟨_, _, j₁,
            j₂ (by intro c; cases c), ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun h => by cases h⟩⟩
          · simp [layer.Chain.Insts.Fictionet_coreLayerTakes.arrive, layer.arrive_through, e₁, e₂]
          all_goals simp [dk.lower, dk.upper, answer, lk.up, lk.down, eb, ev, ed, eu, ea, eh]
        | Refused why =>
          obtain ⟨s₃, e₃, j₃⟩ := ha.refused now hok b x why i₁ e₁ hb₂
          refine ⟨.Done, { s with lower := s₃, upper := s₂ }, ?_, trivial, Or.inl ⟨[], fun _ => ⟨_, _, j₃,
            j₂ (by intro c; cases c), ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun h => by cases h⟩⟩
          · simp [layer.Chain.Insts.Fictionet_coreLayerTakes.arrive, layer.arrive_through, e₁, e₂,
              e₃]
          all_goals simp [dk.lower, dk.upper, answer, Item.asked, lk.up, lk.down, eb, ev, ed, eu, ea, eh]
        | Up y =>
          refine ⟨.Up y, { s with lower := s₁, upper := s₂ }, ?_, trivial, Or.inl ⟨[], fun _ => ⟨_, _, j₁,
            j₂ (by intro c; cases c), ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun h => by cases h⟩⟩
          · simp [layer.Chain.Insts.Fictionet_coreLayerTakes.arrive, layer.arrive_through, e₁, e₂]
          all_goals simp [dk.lower, dk.upper, answer, lk.up, lk.down, eb, ev, ed, eu, ea, eh]
        | Held =>
          have hon := chain_heldOn (lo := lo) (up := up) (I₁ := I₁) (I₂ := I₂) (backU := backU)
            (s := { s with lower := s₁, upper := s₂ }) (H := H ++ [.below b]) j₁
            ⟨by simp [answer, lk.up], by simp [answer, lk.down]⟩ (by simp [answer, eb])
            (by simp [answer, ev]) (by simp [answer, ed]) (by simp [answer, eu])
            (by simp [answer, ea]) (by simp [answer, eh]) ⟨by simp [answer, dk.lower],
            by simp [answer, dk.upper]⟩ (hk₂ rfl)
          refine ⟨.Held, { s with lower := s₁, upper := s₂ }, ?_, trivial,
            Or.inl ⟨[], fun h => absurd rfl h, fun _ => by simpa [answer] using hon⟩⟩
          simp [layer.Chain.Insts.Fictionet_coreLayerTakes.arrive, layer.arrive_through, e₁, e₂]
      · refine ⟨.Done, { s with lower := s₁, upper := s₂ }, ?_, trivial, Or.inl ⟨[], fun _ => ⟨_, _, j₁, j₂,
          ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun h => by cases h⟩⟩
        · simp [layer.Chain.Insts.Fictionet_coreLayerTakes.arrive, layer.arrive_through, e₁, e₂]
        all_goals simp [dk.lower, dk.upper, answer, lk.up, lk.down, eb, ev, ed, eu, ea, eh]
  · obtain ⟨u', eu', i₂'⟩ := hu.unblocked i₂
    refine ⟨.Done, { s with lower := s₁, upper := u' }, ?_, trivial, Or.inr ⟨rfl, _, h₂, j₁, i₂',
      ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · simp [layer.Chain.Insts.Fictionet_coreLayerTakes.arrive, layer.arrive_through, e₁, eu']
    all_goals simp [dk.lower, dk.upper, lk.up, lk.down, eb, ev, ed, eu, ea, eh]

/-- One step of what a chain owes up: a record its lower layer owes goes to
the upper layer, which takes it, refuses it (the lower layer answers),
holds it (and lets it go) or hands up its own record; when the lower layer
owes none, the upper layer's own. -/
theorem chain_pull (hl : Lawful lo api₁ b₁ back backM I₁ szM szD okT dL) (ha : Answers lo backM I₁ okT)
    (hu : Lawful up api₂ b₂ backM backU I₂ szU szM okT dU)
    {s : layer.Chain L U Bl Ab Rf Ur Rq Rd N KL Ab' Ur' Rq' Rq N KU Rq'}
    {H : List (Ev Bl Ab' Rq' Ur' Rd Rf Q' A' N)} (now : U64) (hok : okT now)
    (inv : ChainInv lo up I₁ I₂ s H) :
    ∃ p s', (chainT up lo).pull s now = ok (p, s') ∧ ChainInv lo up I₁ I₂ s' (H ++ pulled p) := by
  obtain ⟨h₁, h₂, i₁, i₂, lk, eb, ev, ed, eu, ea, eh, dk⟩ := inv
  obtain ⟨p₁, s₁, e₁, j₁⟩ := hl.pull now hok i₁
  cases p₁ with
  | Nothing =>
    obtain ⟨p₂, s₂, e₂, j₂⟩ := hu.pull now hok i₂
    refine ⟨p₂, { s with lower := s₁, upper := s₂ }, ?_, _, _, j₁, j₂,
      ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [layer.Chain.Insts.Fictionet_coreLayerTakes.pull, layer.pull_through, e₁, e₂]
    all_goals cases p₂ <;> simp [dk.lower, dk.upper, pulled, lk.up, lk.down, eb, ev, ed, eu, ea, eh]
  | Taken =>
    refine ⟨.Taken, { s with lower := s₁ }, ?_, _, h₂, j₁, i₂,
      ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [layer.Chain.Insts.Fictionet_coreLayerTakes.pull, layer.pull_through, e₁]
    all_goals simp [dk.lower, dk.upper, pulled, lk.up, lk.down, eb, ev, ed, eu, ea, eh]
  | Up x =>
    obtain ⟨a₂, s₂, e₂, hb₂, j₂⟩ := hu.arrive now hok x i₂
    rcases j₂ with ⟨ls₂, j₂, hk₂⟩ | ⟨rfl, j₂⟩
    · cases a₂ with
      | Done =>
        refine ⟨.Taken, { s with lower := s₁, upper := s₂ }, ?_, _, _, j₁, j₂ (by intro c; cases c),
          ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [layer.Chain.Insts.Fictionet_coreLayerTakes.pull, layer.pull_through, e₁, e₂]
        all_goals simp [dk.lower, dk.upper, pulled, answer, lk.up, lk.down, eb, ev, ed, eu, ea, eh]
      | Refused why =>
        obtain ⟨s₃, e₃, j₃⟩ := ha.pulled now hok x why i₁ e₁ hb₂
        refine ⟨.Taken, { s with lower := s₃, upper := s₂ }, ?_, _, _, j₃, j₂ (by intro c; cases c),
          ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [layer.Chain.Insts.Fictionet_coreLayerTakes.pull, layer.pull_through, e₁, e₂, e₃]
        all_goals simp [dk.lower, dk.upper, pulled, answer, Item.asked, lk.up, lk.down, eb, ev, ed, eu, ea, eh]
      | Held =>
        obtain ⟨s₂', er₂, j₂'⟩ := (hk₂ rfl).drop
        refine ⟨.Taken, { s with lower := s₁, upper := s₂' }, ?_, _, _, j₁, j₂',
          ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [layer.Chain.Insts.Fictionet_coreLayerTakes.pull, layer.pull_through, e₁, e₂, er₂]
        all_goals simp [dk.lower, dk.upper, pulled, answer, lk.up, lk.down, eb, ev, ed, eu, ea, eh]
      | Up y =>
        refine ⟨.Up y, { s with lower := s₁, upper := s₂ }, ?_, _, _, j₁, j₂ (by intro c; cases c),
          ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [layer.Chain.Insts.Fictionet_coreLayerTakes.pull, layer.pull_through, e₁, e₂]
        all_goals simp [dk.lower, dk.upper, pulled, answer, lk.up, lk.down, eb, ev, ed, eu, ea, eh]
    · refine ⟨.Taken, { s with lower := s₁, upper := s₂ }, ?_, _, _, j₁, j₂,
        ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [layer.Chain.Insts.Fictionet_coreLayerTakes.pull, layer.pull_through, e₁, e₂]
      all_goals simp [dk.lower, dk.upper, pulled, lk.up, lk.down, eb, ev, ed, eu, ea, eh]

theorem chain_call (hu : Lawful up api₂ b₂ backM backU I₂ szU szM okT dU)
    {s : layer.Chain L U Bl Ab Rf Ur Rq Rd N KL Ab' Ur' Rq' Rq N KU Rq'}
    {H : List (Ev Bl Ab' Rq' Ur' Rd Rf Q' A' N)} (now : U64) (hok : okT now) (q : Q')
    (ha : api₂.admits s.upper q) (inv : ChainInv lo up I₁ I₂ s H) :
    ∃ x s', (chainApi (L := L) (Bl := Bl) (Rf := Rf) (Rd := Rd) api₂).call s now q = ok (x, s') ∧
      ChainInv lo up I₁ I₂ s' (H ++ [.above (.call q), .up (.answer x)]) := by
  obtain ⟨h₁, h₂, i₁, i₂, lk, eb, ev, ed, eu, ea, eh, dk⟩ := inv
  obtain ⟨x, s₂, e₂, j₂⟩ := hu.call now hok q ha i₂
  refine ⟨x, { s with upper := s₂ }, ?_, h₁, _, i₁, j₂, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [chainApi, e₂]
  all_goals simp [dk.lower, dk.upper, lk.up, lk.down, eb, ev, ed, eu, ea, eh, eh]

/-- What a chain's `header` answers keeps the chain's invariant, as the
form asks of one layer's: `Now`, with `wrap` and with the SEND's error
passed on; `Never`, with the SEND's error handed up. -/
abbrev ChainHeader (lo : layer.Takes L Bl Ab Rf Ur Rq Rd N KL)
    (up : layer.Takes U Ab Ab' Ur Ur' Rq' Rq N KU) (b₁ b₂ : Nat)
    (I₁ : L → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop)
    (I₂ : U → List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N) → Prop)
    (szU : Rq' → Nat → Prop) (szD : Rd → Nat → Prop) (okT : U64 → Prop)
    (s : layer.Chain L U Bl Ab Rf Ur Rq Rd N KL Ab' Ur' Rq' Rq N KU Rq')
    (H : List (Ev Bl Ab' Rq' Ur' Rd Rf Q' A' N)) (rq : Rq') (o : layer.Sending Rd N) : Prop :=
  (∀ hd, o = .Now hd → hd.len.val ≤ b₁ + b₂ ∧ hd.least.val ≤ b₁ + b₂ ∧
    (∀ (now : U64), okT now → ∀ (out : Slice U8), hd.len.val ≤ out.length →
      szU rq (out.length - hd.len.val) →
      ∃ s' out', (chainT up lo).LayerInst.wrap s now rq out = ok (s', out') ∧
        out'.length = out.length ∧
        out'.val.drop hd.len.val = out.val.drop hd.len.val ∧
        szD hd.requested (pad hd.least.val out'.val).length ∧
        ChainInv lo up I₁ I₂ s' (H ++ [.above (.unit rq (out.val.drop hd.len.val)),
          .down (.unit hd.requested (pad hd.least.val out'.val))])) ∧
    ∀ (now : U64), okT now → ∀ f : N, ChainInv lo up I₁ I₂ s (H ++ [.above (.request rq),
      .down (.request hd.requested), .unsent f, .up (.never f)])) ∧
  ∀ f, o = .Never f → ∀ (now : U64), okT now →
    ChainInv lo up I₁ I₂ s (H ++ [.above (.request rq), .up (.never f)])

theorem chain_header (hl : Lawful lo api₁ b₁ back backM I₁ szM szD okT dL)
    (hu : Lawful up api₂ b₂ backM backU I₂ szU szM okT dU)
    (hpu : PadsNothing up (fun t => ∃ h, I₂ t h))
    (hb : b₁ + b₂ ≤ Usize.max) {s : layer.Chain L U Bl Ab Rf Ur Rq Rd N KL Ab' Ur' Rq' Rq N KU Rq'}
    {H : List (Ev Bl Ab' Rq' Ur' Rd Rf Q' A' N)} (rq : Rq') (inv : ChainInv lo up I₁ I₂ s H) :
    ∃ o, (chainT up lo).LayerInst.header s rq = ok o ∧
      ChainHeader lo up b₁ b₂ I₁ I₂ szU szD okT s H rq o := by
  obtain ⟨h₁, h₂, i₁, i₂, lk, eb, ev, ed, eu, ea, eh, dk⟩ := inv
  obtain ⟨o₂, eh₂, k₂, n₂⟩ := hu.header rq i₂
  cases o₂ with
  | Later =>
    refine ⟨.Later, ?_, And.intro (fun hd h => by cases h) (fun f h => by cases h)⟩
    simp [layer.Chain.Insts.Fictionet_coreLayerLayer.header, layer.header_through, eh₂]
  | Never f =>
    refine ⟨.Never f, ?_, And.intro (fun hd h => by cases h) ?_⟩
    · simp [layer.Chain.Insts.Fictionet_coreLayerLayer.header, layer.header_through, eh₂]
    rintro f' ⟨⟩ now hok
    refine ⟨h₁, _, i₁, n₂ f rfl now hok, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp [dk.lower, dk.upper, lk.up, lk.down, eb, ev, ed, eu, ea, eh]
  | Now inner =>
    obtain ⟨bi, -, k₂, u₂⟩ := k₂ inner rfl
    have pi : inner.least.val ≤ inner.len.val := hpu _ _ _ ⟨h₂, i₂⟩ eh₂
    obtain ⟨o₁, eh₁, k₁, n₁⟩ := hl.header inner.requested i₁
    cases o₁ with
    | Later =>
      refine ⟨.Later, ?_, And.intro (fun hd h => by cases h) (fun f h => by cases h)⟩
      simp [layer.Chain.Insts.Fictionet_coreLayerLayer.header, layer.header_through, eh₂, eh₁]
    | Never f =>
      refine ⟨.Never f, ?_, And.intro (fun hd h => by cases h) ?_⟩
      · simp [layer.Chain.Insts.Fictionet_coreLayerLayer.header, layer.header_through, eh₂, eh₁]
      rintro f' ⟨⟩ now hok
      refine ⟨_, _, n₁ f rfl now hok, u₂ now hok f, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals simp [dk.lower, dk.upper, Item.asked, lk.up, lk.down, eb, ev, ed, eu, ea, eh]
    | Now outer =>
      obtain ⟨bo, bol, k₁, u₁⟩ := k₁ outer rfl
      obtain ⟨il, eil, hil⟩ := usize_add (x := outer.len) (y := inner.least) (by omega)
      obtain ⟨len, el, hlen⟩ := usize_add (x := outer.len) (y := inner.len) (by omega)
      -- The chain's header, either way the least length goes.
      have main : ∀ hdC : layer.Header Rd,
          (chainT up lo).LayerInst.header s rq = ok (.Now hdC) → hdC.len = len →
          hdC.requested = outer.requested →
          (hdC.least = outer.least ∨
            (outer.least.val ≤ hdC.least.val ∧ hdC.least.val ≤ outer.len.val + inner.len.val)) →
          ∃ o, (chainT up lo).LayerInst.header s rq = ok o ∧
            ChainHeader lo up b₁ b₂ I₁ I₂ szU szD okT s H rq o := by
        intro hdC ehC hlC hrC hleC
        refine ⟨.Now hdC, ehC, ?_, fun f h => by cases h⟩
        rintro hd ⟨⟩
        have hlb : hdC.least.val ≤ b₁ + b₂ := by
          rcases hleC with e | ⟨-, e⟩
          · rw [e]; omega
          · omega
        refine ⟨by rw [hlC]; omega, hlb, fun now hok out hout hszU => ?_, fun now hok f => ?_⟩
        · rw [hlC] at hout hszU ⊢
          simp only [Slice.length] at hout hszU
          have hol : outer.len.val ≤ out.length := by simp only [Slice.length]; omega
          obtain ⟨back', eix, hback⟩ := index_from out outer.len hol
          have hsz2 : szU rq ((out.drop outer.len).length - inner.len.val) := by
            have heq : (out.drop outer.len).length - inner.len.val = out.val.length - len.val := by
              simp only [Slice.length, Slice.getElem!_val_drop, List.length_drop]; omega
            rw [heq]; exact hszU
          obtain ⟨s₂, s1, ew₂, l2, d2, sd2, j₂⟩ := k₂ now hok (out.drop outer.len)
            (by simp only [Slice.length, Slice.getElem!_val_drop, List.length_drop]; omega) hsz2
          have hl1 : (back' s1).length = out.length := by
            simp only [Slice.length, hback, List.length_setSlice!]
          have hs1 : s1.val.length = out.val.length - outer.len.val := by
            have := l2; simp only [Slice.length, Slice.getElem!_val_drop, List.length_drop] at this
            exact this
          have hp1 : pad inner.least.val s1.val = s1.val := pad_of_le (by omega)
          have hsz1 : szM inner.requested ((back' s1).length - outer.len.val) := by
            rw [hp1] at sd2
            have heq : (back' s1).length - outer.len.val = s1.val.length := by
              rw [hl1]; simp only [Slice.length]; omega
            rw [heq]; exact sd2
          obtain ⟨s₁, out2, ew₁, l1, d1, sd1, j₁⟩ :=
            k₁ now hok (back' s1) (by rw [hl1]; exact hol) hsz1
          have hd1 : (back' s1).val.drop outer.len.val = s1.val := by
            rw [hback]; exact setSlice_drop _ _ _ hs1 hol
          have hunit : out.val.drop (outer.len.val + inner.len.val) =
              s1.val.drop inner.len.val := by
            rw [d2]; simp [List.drop_drop]
          have hl2 : out2.val.length = out.val.length := by
            have := l1; rw [hl1] at this; simpa [Slice.length] using this
          have hp2 : pad hdC.least.val out2.val = pad outer.least.val out2.val := by
            rcases hleC with e | ⟨e₁, e₂⟩
            · rw [e]
            · exact pad_eq_of (Or.inr ⟨e₁, by omega⟩)
          refine ⟨{ s with lower := s₁, upper := s₂ }, out2, ?_, ?_, ?_, ?_, _, _, j₁, j₂, ⟨?_, ?_⟩,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp [layer.Chain.Insts.Fictionet_coreLayerLayer.wrap, layer.wrap_through, eh₂, eh₁,
              eix, ew₂, ew₁]
          · rw [l1, hl1]
          · simp only [hlen]
            rw [← List.drop_drop, d1, hd1, ← hunit]
          · rw [hrC, hp2]; exact sd1
          all_goals simp [dk.lower, dk.upper, Item.asked, lk.up, lk.down, eb, ev, ed, eu, ea, eh, hd1, hlen, hunit,
            hp1, hp2, hrC]
        · refine ⟨_, _, u₁ now hok f, u₂ now hok f, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          all_goals simp [dk.lower, dk.upper, Item.asked, lk.up, lk.down, eb, ev, ed, eu, ea, eh, hrC]
      by_cases c : outer.least.val < il.val
      · refine main { outer with len := len, least := il } ?_ rfl rfl
          (Or.inr ⟨by simp only; omega, by simp only; omega⟩)
        simp [layer.Chain.Insts.Fictionet_coreLayerLayer.header, layer.header_through, eh₂, eh₁,
          eil, el, c]
      · refine main { outer with len := len } ?_ rfl rfl (Or.inl rfl)
        simp [layer.Chain.Insts.Fictionet_coreLayerLayer.header, layer.header_through, eh₂, eh₁,
          eil, el, c]

theorem chain_want (hl : Lawful lo api₁ b₁ back backM I₁ szM szD okT dL)
    (hu : Lawful up api₂ b₂ backM backU I₂ szU szM okT dU)
    {s : layer.Chain L U Bl Ab Rf Ur Rq Rd N KL Ab' Ur' Rq' Rq N KU Rq'}
    {H : List (Ev Bl Ab' Rq' Ur' Rd Rf Q' A' N)} (now : U64) (hok : okT now) (rq : Rq')
    (inv : ChainInv lo up I₁ I₂ s H) :
    ∃ s', (chainT up lo).LayerInst.want s now rq = ok s' ∧ ChainInv lo up I₁ I₂ s' H := by
  obtain ⟨h₁, h₂, i₁, i₂, lk, eb, ev, ed, eu, ea, eh, dk⟩ := inv
  obtain ⟨o₂, eh₂, -⟩ := hu.header rq i₂
  cases o₂ with
  | Later =>
    obtain ⟨s₂, ew, j₂⟩ := hu.want now hok rq i₂
    exact ⟨{ s with upper := s₂ }, by
      simp [layer.Chain.Insts.Fictionet_coreLayerLayer.want, eh₂, ew], h₁, h₂, i₁, j₂, lk, eb, ev,
      ed, eu, ea, eh, dk⟩
  | Never f =>
    exact ⟨s, by simp [layer.Chain.Insts.Fictionet_coreLayerLayer.want, eh₂], h₁, h₂, i₁, i₂, lk,
      eb, ev, ed, eu, ea, eh, dk⟩
  | Now inner =>
    obtain ⟨s₁, ew, j₁⟩ := hl.want now hok inner.requested i₁
    exact ⟨{ s with lower := s₁ }, by
      simp [layer.Chain.Insts.Fictionet_coreLayerLayer.want, eh₂, ew], h₁, h₂, j₁, i₂, lk, eb, ev,
      ed, eu, ea, eh, dk⟩

theorem chain_wake (hl : Lawful lo api₁ b₁ back backM I₁ szM szD okT dL)
    (hu : Lawful up api₂ b₂ backM backU I₂ szU szM okT dU)
    {s : layer.Chain L U Bl Ab Rf Ur Rq Rd N KL Ab' Ur' Rq' Rq N KU Rq'}
    {H : List (Ev Bl Ab' Rq' Ur' Rd Rf Q' A' N)} (inv : ChainInv lo up I₁ I₂ s H) :
    ∃ w, (chainT up lo).LayerInst.wake s = ok w := by
  obtain ⟨h₁, h₂, i₁, i₂, -⟩ := inv
  obtain ⟨w₁, e₁⟩ := hl.wake i₁
  obtain ⟨w₂, e₂⟩ := hu.wake i₂
  by_cases c : w₁.val < w₂.val
  · exact ⟨w₁, by simp [layer.Chain.Insts.Fictionet_coreLayerLayer.wake, e₁, e₂, c]⟩
  · exact ⟨w₂, by simp [layer.Chain.Insts.Fictionet_coreLayerLayer.wake, e₁, e₂, c]⟩

/-- **The frame of `ChainInv` for deferrals.** When the chain's parts log
deferrals at `now`, each only when it deferred inside (`GrownOnly`), the
chain logs them too, only then, and what crossed the chain and its parts
stays linked as before: only deferrals were added, and every part's
deferral is in the chain's. -/
theorem chain_grown {X P₁ P₂ : Prop} {now : Nat} {H : List (Ev Bl Ab' Rq' Ur' Rd Rf Q' A' N)}
    {h₁ h₁' : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} {h₂ h₂' : List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N)}
    (g₁ : GrownOnly P₁ now h₁ h₁') (g₂ : GrownOnly P₂ now h₂ h₂') (lk : Linked h₁ h₂)
    (eb : belows H = belows h₁) (ev : came H = came h₁) (ed : downs H = downs h₁)
    (eu : outs H = ups h₂) (ea : aboves H = aboves h₂) (eh : losts H = [] ∨ X)
    (dk : KeepsDeferrals h₁ h₂ H) :
    ∃ H', GrownOnly (P₁ ∨ P₂) now H H' ∧ Linked h₁' h₂' ∧
      belows H' = belows h₁' ∧ came H' = came h₁' ∧ downs H' = downs h₁' ∧
      outs H' = ups h₂' ∧ aboves H' = aboves h₂' ∧ (losts H' = [] ∨ X) ∧
      KeepsDeferrals h₁' h₂' H' := by
  obtain ⟨H', gH, dl', du'⟩ := g₁.join g₂ dk.lower dk.upper
  have g₁ := g₁.grown
  have g₂ := g₂.grown
  have gH' := gH.grown
  refine ⟨H', gH, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ⟨dl', du'⟩⟩
  · rw [g₁.ups_eq, g₂.came_eq]; exact lk.up
  · rw [g₁.aboves_eq, g₂.downs_eq]; exact lk.down
  · rw [gH'.belows_eq, g₁.belows_eq]; exact eb
  · rw [gH'.came_eq, g₁.came_eq]; exact ev
  · rw [gH'.downs_eq, g₁.downs_eq]; exact ed
  · rw [gH'.outs_eq, g₂.ups_eq]; exact eu
  · rw [gH'.aboves_eq, g₂.aboves_eq]; exact ea
  · rw [gH'.losts_eq]; exact eh

/-- The lower layer's own output, as the chain's: `emit` writes it, `unsent`
drops it, and `deferred` marks it waiting, each as the lower layer's do. -/
theorem chain_lower_out
    {s : layer.Chain L U Bl Ab Rf Ur Rq Rd N KL Ab' Ur' Rq' Rq N KU Rq'}
    {H : List (Ev Bl Ab' Rq' Ur' Rd Rf Q' A' N)} {h₁ : List (Ev Bl Ab Rq Ur Rd Rf Q A N)}
    {h₂ : List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N)} {t₁ : L} {u : U} {now : U64}
    {hd : layer.Header Rd} (i₂ : I₂ u h₂) (lk : Linked h₁ h₂)
    (eb : belows H = belows h₁) (ev : came H = came h₁) (ed : downs H = downs h₁)
    (eu : outs H = ups h₂) (ea : aboves H = aboves h₂)
    (eh : losts H = [] ∨
      ((∃ t now b t', lo.arrive t now b = ok (.Held, t')) ∧
       (∃ t now b y t', up.arrive t now b = ok (.Up y, t'))))
    (dk : KeepsDeferrals h₁ h₂ H)
    (ke : ∀ out : Slice U8, out.length = hd.len.val →
      ∃ s'' out', lo.LayerInst.emit t₁ now out = ok (s'', out') ∧ out'.length = hd.len.val ∧
        I₁ s'' (h₁ ++ [.down (.unit hd.requested out'.val)]))
    (ku : ∀ f : N, ∃ s'', lo.LayerInst.unsent t₁ now f = ok s'' ∧
      I₁ s'' (h₁ ++ [.down (.request hd.requested), .unsent f]))
    (kd : ∃ s'', lo.LayerInst.deferred t₁ now = ok s'' ∧
      I₁ s'' (h₁ ++ [.deferred (callTime now)])) :
    (∀ out : Slice U8, out.length = hd.len.val →
      ∃ s'' out', (chainT up lo).LayerInst.emit { s with lower := t₁, upper := u, pending := .Lower }
          now out = ok (s'', out') ∧ out'.length = hd.len.val ∧
        ChainInv lo up I₁ I₂ s'' (H ++ [.down (.unit hd.requested out'.val)])) ∧
    (∀ f : N, ∃ s'', (chainT up lo).LayerInst.unsent
        { s with lower := t₁, upper := u, pending := .Lower } now f = ok s'' ∧
      ChainInv lo up I₁ I₂ s'' (H ++ [.down (.request hd.requested), .unsent f])) ∧
    (∃ s'', (chainT up lo).LayerInst.deferred
        { s with lower := t₁, upper := u, pending := .Lower } now = ok s'' ∧
      ChainInv lo up I₁ I₂ s'' (H ++ [.deferred (callTime now)])) := by
  refine ⟨fun out hl' => ?_, fun f => ?_, ?_⟩
  · obtain ⟨t₁', out', ee, l', j₁'⟩ := ke out hl'
    refine ⟨{ s with lower := t₁', upper := u, pending := .Nothing }, out', ?_, l', _, h₂, j₁', i₂,
      ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [layer.Chain.Insts.Fictionet_coreLayerLayer.emit, layer.emit_through, ee]
    all_goals simp [dk.lower, dk.upper, lk.up, lk.down, eb, ev, ed, eu, ea, eh]
  · obtain ⟨t₁', eu', j₁'⟩ := ku f
    refine ⟨{ s with lower := t₁', upper := u, pending := .Nothing }, ?_, _, h₂, j₁', i₂,
      ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [layer.Chain.Insts.Fictionet_coreLayerLayer.unsent, layer.unsent_through, eu']
    all_goals simp [dk.lower, dk.upper, lk.up, lk.down, eb, ev, ed, eu, ea, eh]
  · obtain ⟨t₁', ed', j₁'⟩ := kd
    refine ⟨{ s with lower := t₁', upper := u, pending := .Nothing }, ?_, _, h₂, j₁', i₂,
      ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, deferreds_grow dk.lower (by simp), deferreds_grow_right dk.upper⟩
    · simp [layer.Chain.Insts.Fictionet_coreLayerLayer.deferred, layer.deferred_through, ed']
    all_goals simp [lk.up, lk.down, eb, ev, ed, eu, ea, eh]

theorem chain_prepare (hl : Lawful lo api₁ b₁ back backM I₁ szM szD okT dL)
    (hu : Lawful up api₂ b₂ backM backU I₂ szU szM okT dU)
    (hb : b₁ + b₂ ≤ Usize.max) {s : layer.Chain L U Bl Ab Rf Ur Rq Rd N KL Ab' Ur' Rq' Rq N KU Rq'}
    {H : List (Ev Bl Ab' Rq' Ur' Rd Rf Q' A' N)} (now : U64) (ht : okT now)
    (inv : ChainInv lo up I₁ I₂ s H) :
    ∃ o s' H', (chainT up lo).LayerInst.prepare s now = ok (o, s') ∧
      GrownOnly (ChainInside lo up dL dU s now) (callTime now) H H' ∧
      ChainInv lo up I₁ I₂ s' H' ∧
      ∀ hd, o = some hd → hd.len.val ≤ b₁ + b₂ ∧ szD hd.requested hd.len.val ∧
        (∀ out : Slice U8, out.length = hd.len.val →
          ∃ s'' out', (chainT up lo).LayerInst.emit s' now out = ok (s'', out') ∧
            out'.length = hd.len.val ∧
            ChainInv lo up I₁ I₂ s'' (H' ++ [.down (.unit hd.requested out'.val)])) ∧
        (∀ f : N, ∃ s'', (chainT up lo).LayerInst.unsent s' now f = ok s'' ∧
          ChainInv lo up I₁ I₂ s'' (H' ++ [.down (.request hd.requested), .unsent f])) ∧
        (∃ s'', (chainT up lo).LayerInst.deferred s' now = ok s'' ∧
          ChainInv lo up I₁ I₂ s'' (H' ++ [.deferred (callTime now)])) := by
  obtain ⟨h₁, h₂, i₁, i₂, lk, eb, ev, ed, eu, ea, eh, dk⟩ := inv
  obtain ⟨o₁, s₁, h₁', ep₁, g₁, j₁, k₁⟩ := hl.prepare now ht i₁
  -- The chain logs the deferrals its lower part logged.
  obtain ⟨H₁, gH₁, lk, eb, ev, ed, eu, ea, eh, dk⟩ :=
    chain_grown g₁ (GrownOnly.refl (P := False) (now := callTime now) h₂) lk eb ev ed eu ea eh dk
  have gH₁ := gH₁.mono (P' := ChainInside lo up dL dU s now) fun p => Or.inl (p.resolve_right id)
  cases o₁ with
  | some hd₁ =>
    obtain ⟨bd, sd, ke, ku, kd⟩ := k₁ hd₁ rfl
    refine ⟨some hd₁, { s with lower := s₁, upper := s.upper, pending := .Lower }, H₁, ?_, gH₁,
      ⟨_, h₂, j₁, i₂, lk, eb, ev, ed, eu, ea, eh, dk⟩, ?_⟩
    · simp [layer.Chain.Insts.Fictionet_coreLayerLayer.prepare, layer.prepare_through, ep₁]
    · rintro hd ⟨⟩
      exact ⟨by omega, sd, chain_lower_out (s := s) i₂ lk eb ev ed eu ea eh dk ke ku kd⟩
  | none =>
    obtain ⟨o₂, s₂, h₂', ep₂, g₂, j₂, k₂⟩ := hu.prepare now ht i₂
    -- The chain logs the deferrals its upper part logged.
    obtain ⟨H₂, gH₂, lk, eb, ev, ed, eu, ea, eh, dk⟩ :=
      chain_grown (GrownOnly.refl (P := False) (now := callTime now) h₁') g₂ lk eb ev ed eu ea eh dk
    have gH := gH₁.trans (gH₂.mono fun p => Or.inr ⟨s₁, ep₁, Or.inl (p.resolve_left id)⟩)
    cases o₂ with
    | none =>
      refine ⟨none, { s with lower := s₁, upper := s₂, pending := .Nothing }, H₂, ?_, gH,
        ⟨_, _, j₁, j₂, lk, eb, ev, ed, eu, ea, eh, dk⟩, fun hd h => by cases h⟩
      simp [layer.Chain.Insts.Fictionet_coreLayerLayer.prepare, layer.prepare_through, ep₁, ep₂]
    | some unit =>
      obtain ⟨bu, sdu, k₂, ku₂, kd₂⟩ := k₂ unit rfl
      obtain ⟨o₃, ehd, kh, kn⟩ := hl.header unit.requested j₁
      -- After the lower layer was told (`want`) or the upper layer's unit dropped
      -- (`unsent`): the lower layer's own output, if it has one.
      have after : ∀ (t₃ : L) (u : U) (H₀ : List (Ev Bl Ab' Rq' Ur' Rd Rf Q' A' N)),
          ChainInv lo up I₁ I₂ { s with lower := t₃, upper := u } H₀ →
          ∃ o s' H', layer.prepare_lower lo.LayerInst t₃ s.pending now = ok (o, s'.lower, s'.pending) ∧
            s'.upper = u ∧ GrownOnly (dL t₃ now ∨ False) (callTime now) H₀ H' ∧ ChainInv lo up I₁ I₂ s' H' ∧
            ∀ hd, o = some hd → hd.len.val ≤ b₁ + b₂ ∧ szD hd.requested hd.len.val ∧
              (∀ out : Slice U8, out.length = hd.len.val →
                ∃ s'' out', (chainT up lo).LayerInst.emit s' now out = ok (s'', out') ∧
                  out'.length = hd.len.val ∧
                  ChainInv lo up I₁ I₂ s'' (H' ++ [.down (.unit hd.requested out'.val)])) ∧
              (∀ f : N, ∃ s'', (chainT up lo).LayerInst.unsent s' now f = ok s'' ∧
                ChainInv lo up I₁ I₂ s'' (H' ++ [.down (.request hd.requested), .unsent f])) ∧
              (∃ s'', (chainT up lo).LayerInst.deferred s' now = ok s'' ∧
                ChainInv lo up I₁ I₂ s'' (H' ++ [.deferred (callTime now)])) := by
        intro t₃ u H₀ ⟨h₃, h₄, j₃, i₄, lk', eb', ev', ed', eu', ea', eh', dk'⟩
        obtain ⟨o₄, s₄, h₃', ep₄, g₄, j₄, k₄⟩ := hl.prepare now ht j₃
        obtain ⟨H', gH', lk', eb', ev', ed', eu', ea', eh', dk'⟩ :=
          chain_grown g₄ (GrownOnly.refl (P := False) (now := callTime now) h₄) lk' eb' ev' ed' eu' ea' eh' dk'
        cases o₄ with
        | none =>
          exact ⟨none, { s with lower := s₄, upper := u, pending := .Nothing }, H', by
            simp [layer.prepare_lower, ep₄], rfl, gH', ⟨_, h₄, j₄, i₄, lk', eb', ev', ed', eu', ea',
            eh', dk'⟩, fun hd h => by cases h⟩
        | some hd₄ =>
          obtain ⟨bd, sd, ke, ku, kd⟩ := k₄ hd₄ rfl
          refine ⟨some hd₄, { s with lower := s₄, upper := u, pending := .Lower }, H', by
            simp [layer.prepare_lower, ep₄], rfl, gH', ⟨_, h₄, j₄, i₄, lk', eb', ev', ed', eu', ea',
            eh', dk'⟩, ?_⟩
          rintro hd ⟨⟩
          exact ⟨by omega, sd, chain_lower_out (s := s) i₄ lk' eb' ev' ed' eu' ea' eh' dk' ke ku kd⟩
      cases o₃ with
      | Later =>
        obtain ⟨s₃, ew, j₃⟩ := hl.want now ht unit.requested j₁
        obtain ⟨s₂d, ed₂, j₂d⟩ := kd₂
        -- The upper part's output deferred inside the chain: the chain logs it too.
        obtain ⟨H₃, gH₃, lk, eb, ev, ed, eu, ea, eh, dk⟩ :=
          chain_grown (GrownOnly.refl (P := False) (now := callTime now) h₁')
            (GrownOnly.one (P := True) trivial h₂') lk eb ev ed eu ea eh dk
        obtain ⟨o, s', H', ep, eup, gH', inv', k⟩ :=
          after s₃ s₂d H₃ ⟨_, _, j₃, j₂d, lk, eb, ev, ed, eu, ea, eh, dk⟩
        have later : ChainInside lo up dL dU s now :=
          Or.inr ⟨s₁, ep₁, Or.inr ⟨unit, s₂, ep₂, Or.inl ehd⟩⟩
        refine ⟨o, s', H', ?_, gH.trans ((gH₃.mono fun _ => later).trans (gH'.mono fun _ => later)),
          inv', k⟩
        rcases s' with ⟨l', u', p'⟩
        simp only at eup ep
        subst eup
        simp [layer.Chain.Insts.Fictionet_coreLayerLayer.prepare, layer.prepare_through, ep₁, ep₂,
          ehd, ew, ed₂, ep]
      | Never f =>
        obtain ⟨s₂', eus, j₂'⟩ := ku₂ f
        obtain ⟨o, s', H', ep, eup, gH', inv', k⟩ := after s₁ s₂' H₂ ⟨_, _, kn f rfl now ht, j₂',
          ⟨by simp [lk.up], by simp [Item.asked, lk.down]⟩, by simp [eb], by simp [ev],
          by simp [ed], by simp [eu], by simp [ea], eh, by simp [dk.lower], by simp [dk.upper]⟩
        refine ⟨o, s', H', ?_, gH.trans (gH'.mono fun p =>
          Or.inr ⟨s₁, ep₁, Or.inr ⟨unit, s₂, ep₂, Or.inr ⟨f, ehd, p.resolve_right id⟩⟩⟩), inv', k⟩
        rcases s' with ⟨l', u', p'⟩
        simp only at eup ep
        subst eup
        simp [layer.Chain.Insts.Fictionet_coreLayerLayer.prepare, layer.prepare_through, ep₁, ep₂,
          ehd, eus, ep]
      | Now outer =>
        obtain ⟨bo, bol, kw, uw⟩ := kh outer rfl
        obtain ⟨en, een, hen⟩ := usize_add (x := outer.len) (y := unit.len) (by omega)
        have hsd : szD outer.requested (max en.val outer.least.val) := by
          let dummy : Slice U8 := Slice.from (List.replicate en.val 0#u8) (by simp; scalar_tac)
          have hdl : outer.len.val ≤ dummy.length := by simp [dummy, Slice.length]; omega
          have hdsz : szM unit.requested (dummy.length - outer.len.val) := by
            have : dummy.length - outer.len.val = unit.len.val := by simp [dummy, Slice.length]; omega
            rw [this]; exact sdu
          obtain ⟨_, out', _, hl', _, sd', _⟩ := kw now ht dummy hdl hdsz
          have hpl : (pad outer.least.val out'.val).length = max en.val outer.least.val := by
            rw [pad_length]
            have : out'.val.length = en.val := by simpa [dummy, Slice.length] using hl'
            omega
          rwa [hpl] at sd'
        -- The chain's output, of the length its `prepare` answers either way.
        have emitOk : ∀ L' : Usize, L'.val = max en.val outer.least.val →
            ∀ out : Slice U8, out.length = L'.val →
            ∃ s'' out', (chainT up lo).LayerInst.emit
                { s with lower := s₁, upper := s₂, pending := .Upper outer.len unit.requested en }
                now out = ok (s'', out') ∧ out'.length = L'.val ∧
              ChainInv lo up I₁ I₂ s'' (H₂ ++ [.down (.unit outer.requested out'.val)]) := by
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
          have hsub2sz : szM unit.requested (sub2.length - outer.len.val) := by
            have : sub2.length - outer.len.val = unit.len.val := by
              simp only [Slice.length, hsub2v, List.length_append, htake, hs1]; omega
            rw [this]; exact sdu
          obtain ⟨s₁', s3, ew₁, l3, d3, -, j₁'⟩ := kw now ht sub2 hsub2l hsub2sz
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
              _, _, j₁', j₂', ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · simp [layer.Chain.Insts.Fictionet_coreLayerLayer.emit, layer.emit_through, ei1, ee₂,
                ei2, ew₁, Slice.len_val, Slice.length, hl2, cf, ei3, ez]
            · simp only [Slice.length]; rw [hfin]; simp [pad, hs3]; omega
            all_goals simp [dk.lower, dk.upper, Item.asked, lk.up, lk.down, eb, ev, ed, eu, ea, eh, hdrop, hfin]
          · have hL : out.val.length = en.val := by omega
            have hfin : (back2 s3).val = pad outer.least.val s3.val := by
              rw [pad_of_le (by omega), hout2, List.drop_of_length_le (by omega)]
              simp
            refine ⟨{ s with lower := s₁', upper := s₂', pending := .Nothing }, back2 s3, ?_, ?_,
              _, _, j₁', j₂', ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · simp [layer.Chain.Insts.Fictionet_coreLayerLayer.emit, layer.emit_through, ei1, ee₂,
                ei2, ew₁, Slice.len_val, Slice.length, hl2, hL]
            · simp only [Slice.length]; omega
            all_goals simp [dk.lower, dk.upper, Item.asked, lk.up, lk.down, eb, ev, ed, eu, ea, eh, hdrop, hfin]
        -- The chain's output dropped: the upper layer drops its unit, the lower
        -- layer passes the error up as its SEND's.
        have unsentOk : ∀ f : N, ∃ s'', (chainT up lo).LayerInst.unsent
              { s with lower := s₁, upper := s₂, pending := .Upper outer.len unit.requested en }
              now f = ok s'' ∧
            ChainInv lo up I₁ I₂ s'' (H₂ ++ [.down (.request outer.requested), .unsent f]) := by
          intro f
          obtain ⟨s₂', eus, j₂'⟩ := ku₂ f
          refine ⟨{ s with lower := s₁, upper := s₂', pending := .Nothing }, ?_, _, _, uw now ht f, j₂',
            ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp [layer.Chain.Insts.Fictionet_coreLayerLayer.unsent, layer.unsent_through, eus]
          all_goals simp [dk.lower, dk.upper, Item.asked, lk.up, lk.down, eb, ev, ed, eu, ea, eh]
        have deferredOk : ∃ s'', (chainT up lo).LayerInst.deferred
              { s with lower := s₁, upper := s₂, pending := .Upper outer.len unit.requested en }
              now = ok s'' ∧
            ChainInv lo up I₁ I₂ s'' (H₂ ++ [.deferred (callTime now)]) := by
          obtain ⟨s₂d, ed₂, j₂d⟩ := kd₂
          refine ⟨{ s with lower := s₁, upper := s₂d, pending := .Nothing }, ?_, _, _, j₁, j₂d,
            ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, deferreds_grow_right dk.lower, deferreds_grow dk.upper (by simp)⟩
          · simp [layer.Chain.Insts.Fictionet_coreLayerLayer.deferred, layer.deferred_through, ed₂]
          all_goals simp [lk.up, lk.down, eb, ev, ed, eu, ea, eh]
        by_cases c : en.val < outer.least.val
        · refine ⟨some { outer with len := outer.least, least := 0#usize },
            { s with lower := s₁, upper := s₂, pending := .Upper outer.len unit.requested en }, H₂, ?_,
            gH, ⟨_, _, j₁, j₂, lk, eb, ev, ed, eu, ea, eh, dk⟩, ?_⟩
          · simp [layer.Chain.Insts.Fictionet_coreLayerLayer.prepare, layer.prepare_through, ep₁,
              ep₂, ehd, een, c]
          rintro hd ⟨⟩
          have hmax : outer.least.val = max en.val outer.least.val := by omega
          exact ⟨by simp only; omega, by change szD outer.requested outer.least.val; rw [hmax]; exact hsd,
            emitOk _ (by simp only; omega), unsentOk, deferredOk⟩
        · refine ⟨some { outer with len := en, least := 0#usize },
            { s with lower := s₁, upper := s₂, pending := .Upper outer.len unit.requested en }, H₂, ?_,
            gH, ⟨_, _, j₁, j₂, lk, eb, ev, ed, eu, ea, eh, dk⟩, ?_⟩
          · simp [layer.Chain.Insts.Fictionet_coreLayerLayer.prepare, layer.prepare_through, ep₁,
              ep₂, ehd, een, c]
          rintro hd ⟨⟩
          have hmax : en.val = max en.val outer.least.val := by omega
          exact ⟨by simp only; omega, by change szD outer.requested en.val; rw [hmax]; exact hsd,
            emitOk _ (by simp only; omega), unsentOk, deferredOk⟩

/-- A chain is lawful, its parts linked, when its lower layer is lawful and
takes refusals of what it hands up, its upper layer is lawful and refuses
only with refusals that hold the record it was given, as the lower layer
reads them, and their lengths add up inside a `usize`. -/
theorem chain_lawful (hl : Lawful lo api₁ b₁ back backM I₁ szM szD okT dL) (ha : Answers lo backM I₁ okT)
    (hu : Lawful up api₂ b₂ backM backU I₂ szU szM okT dU) (hpu : PadsNothing up (fun t => ∃ h, I₂ t h))
    (hb : b₁ + b₂ ≤ Usize.max) :
    Lawful (chainT up lo) (chainApi (L := L) (Bl := Bl) (Rf := Rf) (Rd := Rd) api₂) (b₁ + b₂)
      back backU (ChainInv lo up I₁ I₂) szU szD okT (ChainInside lo up dL dU) where
  arrive now ht b inv := chain_arrive hl ha hu now ht b inv
  pull now ht inv := chain_pull hl ha hu now ht inv
  call now ht q ha inv := chain_call hu now ht q ha inv
  header rq inv := chain_header hl hu hpu hb rq inv
  want now ht rq inv := chain_want hl hu now ht rq inv
  prepare now ht inv := chain_prepare hl hu hb now ht inv
  unblocked := by
    intro s H ⟨h₁, h₂, i₁, i₂, lk, eb, ev, ed, eu, ea, eh, dk⟩
    obtain ⟨u', eu', i₂'⟩ := hu.unblocked i₂
    exact ⟨{ s with upper := u' },
      by simp [chainT, layer.Chain.Insts.Fictionet_coreLayerLayer.unblocked, eu'],
      h₁, h₂, i₁, i₂', lk, eb, ev, ed, eu, ea, eh, dk⟩
  wake inv := chain_wake hl hu inv

/-- A chain takes a refusal of what it handed up when its upper layer does:
`Chain::refused` gives it to the upper layer, which handed the record up.
So a chain is a lower layer like any other, and chains nest on either
side. -/
theorem chain_answers (hl : Lawful lo api₁ b₁ back backM I₁ szM szD okT dL)
    (ha : Answers lo backM I₁ okT) (hu : Lawful up api₂ b₂ backM backU I₂ szU szM okT dU)
    (hau : Answers up backU I₂ okT) :
    Answers (chainT up lo) backU (ChainInv lo up I₁ I₂) okT where
  refused := by
    intro s H s' now ht b y why inv ea hb
    obtain ⟨h₁, h₂, i₁, i₂, lk, eb, ev, ed, eu, ea', eh, dk⟩ := inv
    obtain ⟨a₁, s₁, e₁, hb₁, j₁⟩ := hl.arrive now ht b i₁
    rcases j₁ with ⟨ls₁, j₁, hk₁⟩ | ⟨rfl, j₁⟩
    · cases a₁ with
      | Done =>
        obtain ⟨u', eu', -⟩ := hu.unblocked i₂
        simp [layer.Chain.Insts.Fictionet_coreLayerTakes.arrive, layer.arrive_through, e₁, eu'] at ea
      | Refused f =>
        simp [layer.Chain.Insts.Fictionet_coreLayerTakes.arrive, layer.arrive_through, e₁] at ea
      | Held =>
        obtain ⟨l', u', eht, -⟩ := chain_held hu now ht b i₂ lk eb ev ed eu ea' eh dk ls₁
          ⟨_, _, _, _, e₁⟩ (hk₁ rfl)
        simp [layer.Chain.Insts.Fictionet_coreLayerTakes.arrive, layer.arrive_through, e₁,
          eht] at ea
      | Up x =>
        obtain ⟨a₂, s₂, e₂, hb₂, j₂⟩ := hu.arrive now ht x i₂
        rcases j₂ with ⟨ls₂, j₂, -⟩ | ⟨rfl, j₂⟩
        · cases a₂ with
          | Done =>
            simp [layer.Chain.Insts.Fictionet_coreLayerTakes.arrive, layer.arrive_through, e₁,
              e₂] at ea
          | Held =>
            simp [layer.Chain.Insts.Fictionet_coreLayerTakes.arrive, layer.arrive_through, e₁,
              e₂] at ea
          | Refused w =>
            obtain ⟨s₃, e₃, -⟩ := ha.refused now ht b x w i₁ e₁ hb₂
            simp [layer.Chain.Insts.Fictionet_coreLayerTakes.arrive, layer.arrive_through, e₁,
              e₂, e₃] at ea
          | Up y' =>
            simp [layer.Chain.Insts.Fictionet_coreLayerTakes.arrive, layer.arrive_through, e₁,
              e₂] at ea
            obtain ⟨rfl, rfl⟩ := ea
            obtain ⟨s₃, er, j₃⟩ := hau.refused now ht x y' why i₂ e₂ hb
            refine ⟨{ s with lower := s₁, upper := s₃ }, ?_, _, _, j₁ (by intro c; cases c), j₃,
              ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · simp [layer.Chain.Insts.Fictionet_coreLayerTakes.refused, er]
            all_goals simp [dk.lower, dk.upper, answer, lk.up, lk.down, eb, ev, ed, eu, ea', eh]
        · simp [layer.Chain.Insts.Fictionet_coreLayerTakes.arrive, layer.arrive_through, e₁,
            e₂] at ea
    · obtain ⟨u', eu', -⟩ := hu.unblocked i₂
      simp [layer.Chain.Insts.Fictionet_coreLayerTakes.arrive, layer.arrive_through, e₁, eu'] at ea
  pulled := by
    intro s H s' now ht y why inv ep hb
    obtain ⟨h₁, h₂, i₁, i₂, lk, eb, ev, ed, eu, ea', eh, dk⟩ := inv
    obtain ⟨p₁, s₁, e₁, j₁⟩ := hl.pull now ht i₁
    cases p₁ with
    | Nothing =>
      obtain ⟨p₂, s₂, e₂, j₂⟩ := hu.pull now ht i₂
      cases p₂ with
      | Up y' =>
        simp [layer.Chain.Insts.Fictionet_coreLayerTakes.pull, layer.pull_through, e₁, e₂] at ep
        obtain ⟨rfl, rfl⟩ := ep
        obtain ⟨s₃, er, j₃⟩ := hau.pulled now ht y' why i₂ e₂ hb
        refine ⟨{ s with lower := s₁, upper := s₃ }, by simp [layer.Chain.Insts.Fictionet_coreLayerTakes.refused, er], _, _,
          (by simpa [pulled] using j₁), j₃, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        all_goals simp [dk.lower, dk.upper, pulled, lk.up, lk.down, eb, ev, ed, eu, ea', eh]
      | Taken => simp [layer.Chain.Insts.Fictionet_coreLayerTakes.pull, layer.pull_through, e₁, e₂] at ep
      | Nothing => simp [layer.Chain.Insts.Fictionet_coreLayerTakes.pull, layer.pull_through, e₁, e₂] at ep
    | Taken => simp [layer.Chain.Insts.Fictionet_coreLayerTakes.pull, layer.pull_through, e₁] at ep
    | Up x =>
      obtain ⟨a₂, s₂, e₂, hb₂, j₂⟩ := hu.arrive now ht x i₂
      rcases j₂ with ⟨ls₂, j₂, hk₂⟩ | ⟨rfl, j₂⟩
      · cases a₂ with
        | Done => simp [layer.Chain.Insts.Fictionet_coreLayerTakes.pull, layer.pull_through, e₁, e₂] at ep
        | Held =>
          obtain ⟨s₂', er₂, -⟩ := (hk₂ rfl).drop
          simp [layer.Chain.Insts.Fictionet_coreLayerTakes.pull, layer.pull_through, e₁, e₂, er₂] at ep
        | Refused w =>
          obtain ⟨s₃, e₃, -⟩ := ha.pulled now ht x w i₁ e₁ hb₂
          simp [layer.Chain.Insts.Fictionet_coreLayerTakes.pull, layer.pull_through, e₁, e₂, e₃] at ep
        | Up y' =>
          simp [layer.Chain.Insts.Fictionet_coreLayerTakes.pull, layer.pull_through, e₁, e₂] at ep
          obtain ⟨rfl, rfl⟩ := ep
          obtain ⟨s₃, er, j₃⟩ := hau.refused now ht x y' why i₂ e₂ hb
          refine ⟨{ s with lower := s₁, upper := s₃ }, by simp [layer.Chain.Insts.Fictionet_coreLayerTakes.refused, er], _, _, j₁, j₃,
            ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          all_goals simp [dk.lower, dk.upper, pulled, answer, lk.up, lk.down, eb, ev, ed, eu, ea', eh]
      · simp [layer.Chain.Insts.Fictionet_coreLayerTakes.pull, layer.pull_through, e₁, e₂] at ep

/-- A chain pads nothing behind its header when neither of its layers
does: its least length is its lower layer's, or its upper layer's behind
the lower header, and neither passes the header. -/
theorem chain_padsNothing (hl : Lawful lo api₁ b₁ back backM I₁ szM szD okT dL)
    (hu : Lawful up api₂ b₂ backM backU I₂ szU szM okT dU)
    (hb : b₁ + b₂ ≤ Usize.max) (hpl : PadsNothing lo (fun t => ∃ h, I₁ t h))
    (hpu : PadsNothing up (fun t => ∃ h, I₂ t h)) :
    PadsNothing (chainT up lo) (fun t => ∃ H, ChainInv lo up I₁ I₂ t H) := by
  rintro s rq hd ⟨H, h₁, h₂, i₁, i₂, -⟩ e
  obtain ⟨o₂, eh₂, k₂, -⟩ := hu.header rq i₂
  cases o₂ with
  | Later =>
    simp [layer.Chain.Insts.Fictionet_coreLayerLayer.header, layer.header_through, eh₂] at e
  | Never f =>
    simp [layer.Chain.Insts.Fictionet_coreLayerLayer.header, layer.header_through, eh₂] at e
  | Now inner =>
    have pi := hpu _ _ _ ⟨h₂, i₂⟩ eh₂
    obtain ⟨bi, -, -⟩ := k₂ inner rfl
    obtain ⟨o₁, eh₁, k₁, -⟩ := hl.header inner.requested i₁
    cases o₁ with
    | Later =>
      simp [layer.Chain.Insts.Fictionet_coreLayerLayer.header, layer.header_through, eh₂,
        eh₁] at e
    | Never f =>
      simp [layer.Chain.Insts.Fictionet_coreLayerLayer.header, layer.header_through, eh₂,
        eh₁] at e
    | Now outer =>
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

variable {Bl Ab Ab' Rq Rq' Ur Ur' Rd Rf Rf' Q Q' A A' N : Type}

/-- What a layer tells up, as the pair's: tagged with the layer. -/
def Told.lift (fa : Ab → Ab') (fx : A → A') : Told Ab A N → Told Ab' A' N
  | .record a => .record (fa a)
  | .answer x => .answer (fx x)
  | .never f => .never f

/-- What a layer is asked from above, as the pair is: tagged with the
layer. -/
def Asked.lift {R R' F F' : Type} (fr : R → R') (fu : F → F') (fq : Q → Q') :
    Asked R F Q → Asked R' F' Q'
  | .unit r o => .unit (fr r) o
  | .refusal w => .refusal (fu w)
  | .call q => .call (fq q)
  | .request r => .request (fr r)

/-- A refusal down of one layer of a pair, as the pair's. -/
def Item.lift {R F F' : Type} (ff : F → F') : Item R F → Item R F'
  | .unit r o => .unit r o
  | .refusal f => .refusal (ff f)
  | .request r => .request r

/-- What crossed one layer of a pair, as what crossed the pair: what it
hands up, what it is asked and its API calls are tagged with the layer, a
refusal down is the layer's. -/
def Ev.lift (fa : Ab → Ab') (fr : Rq → Rq') (fu : Ur → Ur') (ff : Rf → Rf') (fq : Q → Q')
    (fx : A → A') : Ev Bl Ab Rq Ur Rd Rf Q A N → Ev Bl Ab' Rq' Ur' Rd Rf' Q' A' N
  | .below b => .below b
  | .offered b => .offered b
  | .unsent f => .unsent f
  | .up t => .up (t.lift fa fx)
  | .above w => .above (w.lift fr fu fq)
  | .down d => .down (d.lift ff)
  | .deferred now => .deferred now
  | .lost t => .lost (t.lift fa fx)
  | .released => .released

@[simp] theorem arrivals_lift (fa : Ab → Ab') (fr : Rq → Rq') (fu : Ur → Ur') (ff : Rf → Rf')
    (fq : Q → Q') (fx : A → A') (es : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) :
    arrivals (es.map (Ev.lift fa fr fu ff fq fx)) = arrivals es := by
  induction es with
  | nil => rfl
  | cons e es ih => cases e <;> simp [Ev.lift, ih]

end Lift

section Pair

variable {A B Bl Ab₁ Ab₂ Rq₁ Rq₂ Ur₁ Ur₂ Rd Rf Q₁ Q₂ X₁ X₂ N KA KB : Type}

/-- The translated `Pair` of two layers side by side over `num`, as a
layer: the second layer's `Layer` is its own. -/
abbrev pairT (num : layer.Routed Bl) (lb : layer.Takes B Bl Ab₂ Rf Ur₂ Rq₂ Rd N KB)
    (la : layer.Takes A Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA) :
    layer.Takes (layer.Pair A B Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA Ab₂ Ur₂ Rq₂ Rd N KB Rq₂) Bl
      (layer.Either Ab₁ Ab₂) (layer.PairRefusal Bl Rf) (layer.Either Ur₁ Ur₂)
      (layer.Either Rq₁ Rq₂) Rd N (layer.Either KA KB) :=
  layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither
    lb lb.LayerInst la num

/-- A pair's API: a call of either layer, answered by it. -/
def pairApi (a₁ : Api A Q₁ X₁) (a₂ : Api B Q₂ X₂) :
    Api (layer.Pair A B Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA Ab₂ Ur₂ Rq₂ Rd N KB Rq₂) (layer.Either Q₁ Q₂)
      (layer.Either X₁ X₂) where
  call s now
    | .First q => do
      let (x, t) ← a₁.call s.first now q
      ok (.First x, { s with first := t })
    | .Second q => do
      let (x, t) ← a₂.call s.second now q
      ok (.Second x, { s with second := t })
  admits s
    | .First q => a₁.admits s.first q
    | .Second q => a₂.admits s.second q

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
      (layer.PairRefusal Bl Rf) (layer.Either Q₁ Q₂) (layer.Either X₁ X₂) N) →
    List (Ev Bl Ab₁ Rq₁ Ur₁ Rd Rf Q₁ X₁ N) → List (Ev Bl Ab₂ Rq₂ Ur₂ Rd Rf Q₂ X₂ N) → Prop
  | nil : Merge num n₁ n₂ [] [] []
  | first {H h₁ h₂} (es : List (Ev Bl Ab₁ Rq₁ Ur₁ Rd Rf Q₁ X₁ N)) : Merge num n₁ n₂ H h₁ h₂ →
      (∀ b ∈ arrivals es, num.protocol b = ok n₁) →
      Merge num n₁ n₂ (H ++ es.map (Ev.lift (Bl := Bl) (Rd := Rd) (Ab' := layer.Either Ab₁ Ab₂) (Rq' := layer.Either Rq₁ Rq₂) (Ur' := layer.Either Ur₁ Ur₂) (Rf' := layer.PairRefusal Bl Rf) (Q' := layer.Either Q₁ Q₂) (A' := layer.Either X₁ X₂) .First .First .First .Refused .First .First))
        (h₁ ++ es) h₂
  | second {H h₁ h₂} (es : List (Ev Bl Ab₂ Rq₂ Ur₂ Rd Rf Q₂ X₂ N)) : Merge num n₁ n₂ H h₁ h₂ →
      (∀ b ∈ arrivals es, num.protocol b = ok n₂ ∧ n₂ ≠ n₁) →
      Merge num n₁ n₂ (H ++ es.map (Ev.lift (Bl := Bl) (Rd := Rd) (Ab' := layer.Either Ab₁ Ab₂) (Rq' := layer.Either Rq₁ Rq₂) (Ur' := layer.Either Ur₁ Ur₂) (Rf' := layer.PairRefusal Bl Rf) (Q' := layer.Either Q₁ Q₂) (A' := layer.Either X₁ X₂) .Second .Second .Second .Refused .Second .Second))
        h₁ (h₂ ++ es)
  | neither {H h₁ h₂} (b : Bl) (n : U8) : Merge num n₁ n₂ H h₁ h₂ →
      num.protocol b = ok n → n ≠ n₁ → n ≠ n₂ →
      Merge num n₁ n₂ (H ++ [.below b, .down (.refusal (.Neither b))]) h₁ h₂

/-- A pair's state: each layer keeps its own invariant, and what crossed the
pair is a merge of what crossed each, by the pair's numbers. -/
abbrev PairInv (num : layer.Routed Bl) (I₁ : A → List (Ev Bl Ab₁ Rq₁ Ur₁ Rd Rf Q₁ X₁ N) → Prop)
    (I₂ : B → List (Ev Bl Ab₂ Rq₂ Ur₂ Rd Rf Q₂ X₂ N) → Prop)
    (s : layer.Pair A B Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA Ab₂ Ur₂ Rq₂ Rd N KB Rq₂)
    (H : List (Ev Bl (layer.Either Ab₁ Ab₂) (layer.Either Rq₁ Rq₂) (layer.Either Ur₁ Ur₂) Rd
      (layer.PairRefusal Bl Rf) (layer.Either Q₁ Q₂) (layer.Either X₁ X₂) N)) : Prop :=
  ∃ h₁ h₂, I₁ s.first h₁ ∧ I₂ s.second h₂ ∧ Merge num s.first_number s.second_number H h₁ h₂

/-- A pair's `prepare` at `now` defers inside: the layer whose turn it is
does so in its own `prepare`, or, that layer having no output, the other
layer does so in its own. -/
def PairInside {KA KB : Type} (la : layer.Takes A Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA)
    (lb : layer.Takes B Bl Ab₂ Rf Ur₂ Rq₂ Rd N KB) (dA : A → U64 → Prop) (dB : B → U64 → Prop)
    (s : layer.Pair A B Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA Ab₂ Ur₂ Rq₂ Rd N KB Rq₂) (now : U64) : Prop :=
  (s.turn = .First ∧ (dA s.first now ∨
    ∃ a₁, la.LayerInst.prepare s.first now = ok (none, a₁) ∧ dB s.second now)) ∨
  (s.turn = .Second ∧ (dB s.second now ∨
    ∃ b₁, lb.LayerInst.prepare s.second now = ok (none, b₁) ∧ dA s.first now))

open Classical in
/-- The first layer of a pair was offered from below exactly the records of
the pair whose number is the first's, in order. -/
theorem Merge.arrivals_first {num : layer.Routed Bl} {n₁ n₂ : U8} {H h₁ h₂}
    (m : Merge (Ab₁ := Ab₁) (Ab₂ := Ab₂) (Rq₁ := Rq₁) (Rq₂ := Rq₂) (Ur₁ := Ur₁) (Ur₂ := Ur₂)
      (Rd := Rd) (Rf := Rf) (Q₁ := Q₁) (Q₂ := Q₂) (X₁ := X₁) (X₂ := X₂) (N := N) num n₁ n₂ H h₁ h₂) :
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
      (Rd := Rd) (Rf := Rf) (Q₁ := Q₁) (Q₂ := Q₂) (X₁ := X₁) (X₂ := X₂) (N := N) num n₁ n₂ H h₁ h₂) :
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

/-- A pair logs the deferrals its first layer logged at `now`. -/
theorem Merge.grown_first {num : layer.Routed Bl} {n₁ n₂ : U8} {H h₁ h₁' h₂} {now : Nat}
    (m : Merge (Ab₁ := Ab₁) (Ab₂ := Ab₂) (Rq₁ := Rq₁) (Rq₂ := Rq₂) (Ur₁ := Ur₁) (Ur₂ := Ur₂)
      (Rd := Rd) (Rf := Rf) (Q₁ := Q₁) (Q₂ := Q₂) (X₁ := X₁) (X₂ := X₂) (N := N) num n₁ n₂ H h₁ h₂)
    {P : Prop} (g : GrownOnly P now h₁ h₁') :
    ∃ H', GrownOnly P now H H' ∧ Merge num n₁ n₂ H' h₁' h₂ := by
  obtain ⟨k, rfl, o⟩ := g
  refine ⟨_, ⟨k, ?_, o⟩, Merge.first (List.replicate k (.deferred now)) m (by simp)⟩
  simp [List.map_replicate, Ev.lift]

/-- A pair logs the deferrals its second layer logged at `now`. -/
theorem Merge.grown_second {num : layer.Routed Bl} {n₁ n₂ : U8} {H h₁ h₂ h₂'} {now : Nat}
    (m : Merge (Ab₁ := Ab₁) (Ab₂ := Ab₂) (Rq₁ := Rq₁) (Rq₂ := Rq₂) (Ur₁ := Ur₁) (Ur₂ := Ur₂)
      (Rd := Rd) (Rf := Rf) (Q₁ := Q₁) (Q₂ := Q₂) (X₁ := X₁) (X₂ := X₂) (N := N) num n₁ n₂ H h₁ h₂)
    {P : Prop} (g : GrownOnly P now h₂ h₂') :
    ∃ H', GrownOnly P now H H' ∧ Merge num n₁ n₂ H' h₁ h₂' := by
  obtain ⟨k, rfl, o⟩ := g
  refine ⟨_, ⟨k, ?_, o⟩, Merge.second (List.replicate k (.deferred now)) m (by simp)⟩
  simp [List.map_replicate, Ev.lift]

/-- The size contract of a pair: each branch keeps its own layer's. -/
def pairSized (s₁ : Rq₁ → Nat → Prop) (s₂ : Rq₂ → Nat → Prop) :
    layer.Either Rq₁ Rq₂ → Nat → Prop
  | .First r, n => s₁ r n
  | .Second r, n => s₂ r n

variable {la : layer.Takes A Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA} {lb : layer.Takes B Bl Ab₂ Rf Ur₂ Rq₂ Rd N KB}
  {a₁ : Api A Q₁ X₁} {a₂ : Api B Q₂ X₂} {num : layer.Routed Bl} {bA bB : Nat}
  {back : Rf → Bl → Prop} {u₁ : Ur₁ → Ab₁ → Prop} {u₂ : Ur₂ → Ab₂ → Prop}
  {IA : A → List (Ev Bl Ab₁ Rq₁ Ur₁ Rd Rf Q₁ X₁ N) → Prop}
  {IB : B → List (Ev Bl Ab₂ Rq₂ Ur₂ Rd Rf Q₂ X₂ N) → Prop}
  {szA : Rq₁ → Nat → Prop} {szB : Rq₂ → Nat → Prop} {szD : Rd → Nat → Prop} {okT : U64 → Prop}
  {dA : A → U64 → Prop} {dB : B → U64 → Prop}

theorem arrival_of {Ab Rq Ur Q X : Type} {b b' : Bl} {a : layer.Arrival Ab Rf}
    {ls : List (Told Ab X N)}
    (h : b' ∈ arrivals ((Ev.below b : Ev Bl Ab Rq Ur Rd Rf Q X N) :: answer a ++ ls.map Ev.lost)) :
    b' = b := by
  have : arrivals (ls.map (Ev.lost (Bl := Bl) (Rq := Rq) (Ur := Ur) (Rd := Rd) (Rf := Rf)
      (Q := Q))) = [] := by
    induction ls <;> simp_all
  cases a <;> simp [answer, this] at h <;> exact h

/-- A unit the first layer of a pair holds is the pair's: `Pair`'s `held`,
`held_refused` and `release` go to the layer that holds it. -/
theorem pair_heldOn_first
    {s : layer.Pair A B Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA Ab₂ Ur₂ Rq₂ Rd N KB Rq₂}
    {H : List (Ev Bl (layer.Either Ab₁ Ab₂) (layer.Either Rq₁ Rq₂) (layer.Either Ur₁ Ur₂) Rd
      (layer.PairRefusal Bl Rf) (layer.Either Q₁ Q₂) (layer.Either X₁ X₂) N)}
    {h₁ : List (Ev Bl Ab₁ Rq₁ Ur₁ Rd Rf Q₁ X₁ N)} {h₂ : List (Ev Bl Ab₂ Rq₂ Ur₂ Rd Rf Q₂ X₂ N)}
    {now : U64}
    (ht : s.holder = .First) (i₂ : IB s.second h₂)
    (mg : Merge num s.first_number s.second_number H h₁ h₂) (k₁ : HeldOn la u₁ IA s.first h₁ now) :
    HeldOn (pairT num lb la) (pairBackUp u₁ u₂) (PairInv num IA IB) s H now where
  drop := by
    obtain ⟨t, er, j⟩ := k₁.drop
    refine ⟨{ s with first := t }, by simp [layer.Pair.Insts.Fictionet_coreLayerHoldsEither.release, ht, er], _, h₂, j, i₂, ?_⟩
    simpa [Ev.lift] using Merge.first [.released] mg (by simp)
  held := by
    obtain ⟨o, eo, ko⟩ := k₁.held
    refine ⟨o.map .First, by cases o <;> simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.held, ht, eo], fun x hx => ?_⟩
    cases o with
    | none => cases hx
    | some x₁ =>
      simp only [Option.map_some, Option.some.injEq] at hx
      subst hx
      obtain ⟨⟨t, er, j⟩, kr⟩ := ko x₁ rfl
      refine ⟨⟨{ s with first := t }, by simp [layer.Pair.Insts.Fictionet_coreLayerHoldsEither.release, ht, er], _, h₂, j, i₂, ?_⟩,
        fun why hw => ?_⟩
      · simpa [Ev.lift, Told.lift] using Merge.first [.up (.record x₁)] mg (by simp)
      · cases why with
        | Second w => exact absurd hw (by simp [pairBackUp])
        | First w =>
          obtain ⟨k, ek, t', er', j'⟩ := kr w hw
          refine ⟨.First k, by simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.held_refused, ek], { s with first := t' },
            by simp [layer.Pair.Insts.Fictionet_coreLayerHoldsEither.release, ht, er'], _, h₂, j', i₂, ?_⟩
          simpa [Ev.lift, Told.lift, Asked.lift] using
            Merge.first [.up (.record x₁), .above (.refusal w)] mg (by simp)

/-- The same for the second layer. -/
theorem pair_heldOn_second
    {s : layer.Pair A B Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA Ab₂ Ur₂ Rq₂ Rd N KB Rq₂}
    {H : List (Ev Bl (layer.Either Ab₁ Ab₂) (layer.Either Rq₁ Rq₂) (layer.Either Ur₁ Ur₂) Rd
      (layer.PairRefusal Bl Rf) (layer.Either Q₁ Q₂) (layer.Either X₁ X₂) N)}
    {h₁ : List (Ev Bl Ab₁ Rq₁ Ur₁ Rd Rf Q₁ X₁ N)} {h₂ : List (Ev Bl Ab₂ Rq₂ Ur₂ Rd Rf Q₂ X₂ N)}
    {now : U64}
    (ht : s.holder = .Second) (i₁ : IA s.first h₁)
    (mg : Merge num s.first_number s.second_number H h₁ h₂) (k₂ : HeldOn lb u₂ IB s.second h₂ now) :
    HeldOn (pairT num lb la) (pairBackUp u₁ u₂) (PairInv num IA IB) s H now where
  drop := by
    obtain ⟨t, er, j⟩ := k₂.drop
    refine ⟨{ s with second := t }, by simp [layer.Pair.Insts.Fictionet_coreLayerHoldsEither.release, ht, er], h₁, _, i₁, j, ?_⟩
    simpa [Ev.lift] using Merge.second [.released] mg (by simp)
  held := by
    obtain ⟨o, eo, ko⟩ := k₂.held
    refine ⟨o.map .Second, by cases o <;> simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.held, ht, eo], fun x hx => ?_⟩
    cases o with
    | none => cases hx
    | some x₂ =>
      simp only [Option.map_some, Option.some.injEq] at hx
      subst hx
      obtain ⟨⟨t, er, j⟩, kr⟩ := ko x₂ rfl
      refine ⟨⟨{ s with second := t }, by simp [layer.Pair.Insts.Fictionet_coreLayerHoldsEither.release, ht, er], h₁, _, i₁, j, ?_⟩,
        fun why hw => ?_⟩
      · simpa [Ev.lift, Told.lift] using Merge.second [.up (.record x₂)] mg (by simp)
      · cases why with
        | First w => exact absurd hw (by simp [pairBackUp])
        | Second w =>
          obtain ⟨k, ek, t', er', j'⟩ := kr w hw
          refine ⟨.Second k, by simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.held_refused, ek], { s with second := t' },
            by simp [layer.Pair.Insts.Fictionet_coreLayerHoldsEither.release, ht, er'], h₁, _, i₁, j', ?_⟩
          simpa [Ev.lift, Told.lift, Asked.lift] using
            Merge.second [.up (.record x₂), .above (.refusal w)] mg (by simp)

theorem pair_arrive (hA : Lawful la a₁ bA back u₁ IA szA szD okT dA)
    (hB : Lawful lb a₂ bB back u₂ IB szB szD okT dB)
    (total : ∀ x, ∃ n, num.protocol x = ok n)
    {s : layer.Pair A B Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA Ab₂ Ur₂ Rq₂ Rd N KB Rq₂}
    {H : List (Ev Bl (layer.Either Ab₁ Ab₂) (layer.Either Rq₁ Rq₂) (layer.Either Ur₁ Ur₂) Rd
      (layer.PairRefusal Bl Rf) (layer.Either Q₁ Q₂) (layer.Either X₁ X₂) N)}
    (now : U64) (ht : okT now) (b : Bl) (inv : PairInv num IA IB s H) :
    ∃ a s', (pairT num lb la).arrive s now b = ok (a, s') ∧ Hands (pairBack back) b a ∧
      ((∃ ls : List (Told (layer.Either Ab₁ Ab₂) (layer.Either X₁ X₂) N),
          (a ≠ .Held → PairInv num IA IB s' (H ++ .below b :: answer a ++ ls.map Ev.lost)) ∧
          (a = .Held → HeldOn (pairT num lb la) (pairBackUp u₁ u₂) (PairInv num IA IB) s'
            (H ++ .below b :: answer a ++ ls.map Ev.lost) now)) ∨
        (a = .Done ∧ PairInv num IA IB s' (H ++ [.offered b]))) := by
  obtain ⟨h₁, h₂, i₁, i₂, mg⟩ := inv
  obtain ⟨n, en⟩ := total b
  by_cases c1 : n = s.first_number
  · obtain ⟨x₁, s₁, e₁, hb₁, j₁⟩ := hA.arrive now ht b i₁
    rcases j₁ with ⟨ls, j₁, hk₁⟩ | ⟨rfl, j₁⟩
    · have mg' := Merge.first (.below b :: answer x₁ ++ ls.map Ev.lost) mg (fun b' hm => by
        rw [arrival_of hm, en, c1])
      have lsl : ∀ (a' : layer.Arrival (layer.Either Ab₁ Ab₂) (layer.PairRefusal Bl Rf)),
          (Ev.below b :: answer x₁ ++ ls.map Ev.lost).map
            (Ev.lift (Bl := Bl) (Rd := Rd) (Ab' := layer.Either Ab₁ Ab₂) (Rq' := layer.Either Rq₁ Rq₂) (Ur' := layer.Either Ur₁ Ur₂) (Rf' := layer.PairRefusal Bl Rf) (Q' := layer.Either Q₁ Q₂) (A' := layer.Either X₁ X₂) .First .First .First .Refused .First .First) =
          Ev.below b :: answer a' ++ (ls.map (Told.lift (Ab' := layer.Either Ab₁ Ab₂) (A' := layer.Either X₁ X₂) .First .First)).map Ev.lost →
          Merge num s.first_number s.second_number
            (H ++ .below b :: answer a' ++ (ls.map (Told.lift (Ab' := layer.Either Ab₁ Ab₂) (A' := layer.Either X₁ X₂) .First .First)).map Ev.lost)
            (h₁ ++ Ev.below b :: answer x₁ ++ ls.map Ev.lost) h₂ := by
        intro a' e
        have := mg'
        rw [e] at this
        simpa only [List.append_assoc] using this
      cases x₁ with
      | Done =>
        refine ⟨.Done, { s with first := s₁ }, ?_, trivial,
          Or.inl ⟨ls.map (Told.lift (Ab' := layer.Either Ab₁ Ab₂) (A' := layer.Either X₁ X₂) .First .First), fun _ => ⟨_, h₂, j₁ (by intro c; cases c), i₂, lsl .Done (by simp [answer, Ev.lift, Function.comp_def])⟩,
            fun h => by cases h⟩⟩
        simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.arrive, en, c1, e₁]
      | Up x =>
        refine ⟨.Up (.First x), { s with first := s₁ }, ?_, trivial,
          Or.inl ⟨ls.map (Told.lift (Ab' := layer.Either Ab₁ Ab₂) (A' := layer.Either X₁ X₂) .First .First), fun _ => ⟨_, h₂, j₁ (by intro c; cases c), i₂, lsl (.Up (.First x)) (by simp [answer, Ev.lift, Told.lift, Function.comp_def])⟩,
            fun h => by cases h⟩⟩
        simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.arrive, en, c1, e₁]
      | Refused f =>
        refine ⟨.Refused (.Refused f), { s with first := s₁ }, ?_, hb₁,
          Or.inl ⟨ls.map (Told.lift (Ab' := layer.Either Ab₁ Ab₂) (A' := layer.Either X₁ X₂) .First .First), fun _ => ⟨_, h₂, j₁ (by intro c; cases c), i₂, lsl (.Refused (.Refused f)) (by simp [answer, Ev.lift, Item.lift, Function.comp_def])⟩,
            fun h => by cases h⟩⟩
        simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.arrive, en, c1, e₁]
      | Held =>
        have mgH := lsl .Held (by simp [answer, Ev.lift, Function.comp_def])
        refine ⟨.Held, { s with first := s₁, holder := .First }, ?_, trivial,
          Or.inl ⟨ls.map (Told.lift (Ab' := layer.Either Ab₁ Ab₂) (A' := layer.Either X₁ X₂) .First .First), fun h => absurd rfl h, fun _ => ?_⟩⟩
        · simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.arrive, en, c1, e₁]
        · exact pair_heldOn_first (s := { s with first := s₁, holder := .First }) rfl i₂
            (mgH) (hk₁ rfl)
    · have mg' := Merge.first [.offered b] mg (fun b' hm => by
        simp at hm; rw [hm, en, c1])
      refine ⟨.Done, { s with first := s₁ }, ?_, trivial, Or.inr ⟨rfl, _, h₂, j₁, i₂, ?_⟩⟩
      · simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.arrive, en, c1, e₁]
      · simpa [Ev.lift] using mg'
  by_cases c2 : n = s.second_number
  · have c1' : ¬ s.second_number = s.first_number := c2 ▸ c1
    obtain ⟨x₂, s₂, e₂, hb₂, j₂⟩ := hB.arrive now ht b i₂
    rcases j₂ with ⟨ls, j₂, hk₂⟩ | ⟨rfl, j₂⟩
    · have mg' := Merge.second (.below b :: answer x₂ ++ ls.map Ev.lost) mg (fun b' hm => by
        rw [arrival_of hm, en, c2]
        exact ⟨rfl, fun h => c1 (c2.trans h)⟩)
      have lsl : ∀ (a' : layer.Arrival (layer.Either Ab₁ Ab₂) (layer.PairRefusal Bl Rf)),
          (Ev.below b :: answer x₂ ++ ls.map Ev.lost).map
            (Ev.lift (Bl := Bl) (Rd := Rd) (Ab' := layer.Either Ab₁ Ab₂) (Rq' := layer.Either Rq₁ Rq₂) (Ur' := layer.Either Ur₁ Ur₂) (Rf' := layer.PairRefusal Bl Rf) (Q' := layer.Either Q₁ Q₂) (A' := layer.Either X₁ X₂) .Second .Second .Second .Refused .Second .Second) =
          Ev.below b :: answer a' ++ (ls.map (Told.lift (Ab' := layer.Either Ab₁ Ab₂) (A' := layer.Either X₁ X₂) .Second .Second)).map Ev.lost →
          Merge num s.first_number s.second_number
            (H ++ .below b :: answer a' ++ (ls.map (Told.lift (Ab' := layer.Either Ab₁ Ab₂) (A' := layer.Either X₁ X₂) .Second .Second)).map Ev.lost)
            h₁ (h₂ ++ Ev.below b :: answer x₂ ++ ls.map Ev.lost) := by
        intro a' e
        have := mg'
        rw [e] at this
        simpa only [List.append_assoc] using this
      cases x₂ with
      | Done =>
        refine ⟨.Done, { s with second := s₂ }, ?_, trivial,
          Or.inl ⟨ls.map (Told.lift (Ab' := layer.Either Ab₁ Ab₂) (A' := layer.Either X₁ X₂) .Second .Second), fun _ => ⟨h₁, _, i₁, j₂ (by intro c; cases c), lsl .Done (by simp [answer, Ev.lift, Function.comp_def])⟩,
            fun h => by cases h⟩⟩
        simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.arrive, en, c2, c1', e₂]
      | Up x =>
        refine ⟨.Up (.Second x), { s with second := s₂ }, ?_, trivial,
          Or.inl ⟨ls.map (Told.lift (Ab' := layer.Either Ab₁ Ab₂) (A' := layer.Either X₁ X₂) .Second .Second), fun _ => ⟨h₁, _, i₁, j₂ (by intro c; cases c), lsl (.Up (.Second x)) (by simp [answer, Ev.lift, Told.lift, Function.comp_def])⟩,
            fun h => by cases h⟩⟩
        simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.arrive, en, c2, c1', e₂]
      | Refused f =>
        refine ⟨.Refused (.Refused f), { s with second := s₂ }, ?_, hb₂,
          Or.inl ⟨ls.map (Told.lift (Ab' := layer.Either Ab₁ Ab₂) (A' := layer.Either X₁ X₂) .Second .Second), fun _ => ⟨h₁, _, i₁, j₂ (by intro c; cases c), lsl (.Refused (.Refused f)) (by simp [answer, Ev.lift, Item.lift, Function.comp_def])⟩,
            fun h => by cases h⟩⟩
        simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.arrive, en, c2, c1', e₂]
      | Held =>
        have mgH := lsl .Held (by simp [answer, Ev.lift, Function.comp_def])
        refine ⟨.Held, { s with second := s₂, holder := .Second }, ?_, trivial,
          Or.inl ⟨ls.map (Told.lift (Ab' := layer.Either Ab₁ Ab₂) (A' := layer.Either X₁ X₂) .Second .Second), fun h => absurd rfl h, fun _ => ?_⟩⟩
        · simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.arrive, en, c2, c1', e₂]
        · exact pair_heldOn_second (s := { s with second := s₂, holder := .Second }) rfl i₁
            (mgH) (hk₂ rfl)
    · have mg' := Merge.second [.offered b] mg (fun b' hm => by
        simp at hm; rw [hm, en, c2]; exact ⟨rfl, fun h => c1 (c2.trans h)⟩)
      refine ⟨.Done, { s with second := s₂ }, ?_, trivial, Or.inr ⟨rfl, h₁, _, i₁, j₂, ?_⟩⟩
      · simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.arrive, en, c2, c1', e₂]
      · simpa [Ev.lift] using mg'
  · refine ⟨.Refused (.Neither b), s, ?_, rfl,
      Or.inl ⟨[], fun _ => ⟨h₁, h₂, i₁, i₂, ?_⟩, fun h => by cases h⟩⟩
    · simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.arrive, en, c1, c2]
    · simpa [answer] using Merge.neither b n mg en c1 c2

/-- One step of what a pair owes up: its first layer's, else its
second's, tagged. -/
theorem pair_pull (hA : Lawful la a₁ bA back u₁ IA szA szD okT dA)
    (hB : Lawful lb a₂ bB back u₂ IB szB szD okT dB)
    {s : layer.Pair A B Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA Ab₂ Ur₂ Rq₂ Rd N KB Rq₂}
    {H : List (Ev Bl (layer.Either Ab₁ Ab₂) (layer.Either Rq₁ Rq₂) (layer.Either Ur₁ Ur₂) Rd
      (layer.PairRefusal Bl Rf) (layer.Either Q₁ Q₂) (layer.Either X₁ X₂) N)}
    (now : U64) (ht : okT now) (inv : PairInv num IA IB s H) :
    ∃ p s', (pairT num lb la).pull s now = ok (p, s') ∧ PairInv num IA IB s' (H ++ pulled p) := by
  obtain ⟨h₁, h₂, i₁, i₂, mg⟩ := inv
  obtain ⟨p₁, t₁, e₁, j₁⟩ := hA.pull now ht i₁
  cases p₁ with
  | Up a =>
    refine ⟨.Up (.First a), { s with first := t₁ }, by simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.pull, e₁], _, h₂, j₁, i₂, ?_⟩
    simpa [pulled, Ev.lift, Told.lift] using Merge.first [.up (.record a)] mg (by simp)
  | Taken =>
    refine ⟨.Taken, { s with first := t₁ }, by simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.pull, e₁], h₁, h₂,
      by simpa [pulled] using j₁, i₂, by simpa [pulled] using mg⟩
  | Nothing =>
    simp only [pulled, List.append_nil] at j₁
    obtain ⟨p₂, t₂, e₂, j₂⟩ := hB.pull now ht i₂
    cases p₂ with
    | Up b =>
      refine ⟨.Up (.Second b), { s with first := t₁, second := t₂ }, by simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.pull, e₁, e₂],
        h₁, _, j₁, j₂, ?_⟩
      simpa [pulled, Ev.lift, Told.lift] using Merge.second [.up (.record b)] mg (by simp)
    | Taken =>
      refine ⟨.Taken, { s with first := t₁, second := t₂ }, by simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.pull, e₁, e₂], h₁, h₂,
        j₁, by simpa [pulled] using j₂, by simpa [pulled] using mg⟩
    | Nothing =>
      refine ⟨.Nothing, { s with first := t₁, second := t₂ }, by simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.pull, e₁, e₂], h₁, h₂,
        j₁, by simpa [pulled] using j₂, by simpa [pulled] using mg⟩

theorem pair_call (hA : Lawful la a₁ bA back u₁ IA szA szD okT dA)
    (hB : Lawful lb a₂ bB back u₂ IB szB szD okT dB)
    {s : layer.Pair A B Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA Ab₂ Ur₂ Rq₂ Rd N KB Rq₂}
    {H : List (Ev Bl (layer.Either Ab₁ Ab₂) (layer.Either Rq₁ Rq₂) (layer.Either Ur₁ Ur₂) Rd
      (layer.PairRefusal Bl Rf) (layer.Either Q₁ Q₂) (layer.Either X₁ X₂) N)}
    (now : U64) (ht : okT now) (q : layer.Either Q₁ Q₂)
    (ha : (pairApi (Bl := Bl) (Ab₁ := Ab₁) (Rf := Rf) (Ur₁ := Ur₁) (Rq₁ := Rq₁) (Rd := Rd)
        (Ab₂ := Ab₂) (Ur₂ := Ur₂) (Rq₂ := Rq₂) a₁ a₂).admits s q)
    (inv : PairInv num IA IB s H) :
    ∃ x s', (pairApi (Bl := Bl) (Ab₁ := Ab₁) (Rf := Rf) (Ur₁ := Ur₁) (Rq₁ := Rq₁) (Rd := Rd)
        (Ab₂ := Ab₂) (Ur₂ := Ur₂) (Rq₂ := Rq₂) a₁ a₂).call s now q = ok (x, s') ∧
      PairInv num IA IB s' (H ++ [.above (.call q), .up (.answer x)]) := by
  obtain ⟨h₁, h₂, i₁, i₂, mg⟩ := inv
  cases q with
  | First q =>
    obtain ⟨x, t, e, j⟩ := hA.call now ht q ha i₁
    refine ⟨.First x, { s with first := t }, by simp [pairApi, e], _, h₂, j, i₂, ?_⟩
    simpa [Ev.lift, Asked.lift, Told.lift] using
      Merge.first [.above (.call q), .up (.answer x)] mg (by simp)
  | Second q =>
    obtain ⟨x, t, e, j⟩ := hB.call now ht q ha i₂
    refine ⟨.Second x, { s with second := t }, by simp [pairApi, e], h₁, _, i₁, j, ?_⟩
    simpa [Ev.lift, Asked.lift, Told.lift] using
      Merge.second [.above (.call q), .up (.answer x)] mg (by simp)

theorem pair_header (hA : Lawful la a₁ bA back u₁ IA szA szD okT dA)
    (hB : Lawful lb a₂ bB back u₂ IB szB szD okT dB)
    {s : layer.Pair A B Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA Ab₂ Ur₂ Rq₂ Rd N KB Rq₂}
    {H : List (Ev Bl (layer.Either Ab₁ Ab₂) (layer.Either Rq₁ Rq₂) (layer.Either Ur₁ Ur₂) Rd
      (layer.PairRefusal Bl Rf) (layer.Either Q₁ Q₂) (layer.Either X₁ X₂) N)}
    (rq : layer.Either Rq₁ Rq₂) (inv : PairInv num IA IB s H) :
    ∃ o, (pairT num lb la).LayerInst.header s rq = ok o ∧
      (∀ hd, o = .Now hd → hd.len.val ≤ max bA bB ∧ hd.least.val ≤ max bA bB ∧
        (∀ (now : U64), okT now → ∀ (out : Slice U8), hd.len.val ≤ out.length →
          pairSized szA szB rq (out.length - hd.len.val) →
          ∃ s' out', (pairT num lb la).LayerInst.wrap s now rq out = ok (s', out') ∧
            out'.length = out.length ∧ out'.val.drop hd.len.val = out.val.drop hd.len.val ∧
            szD hd.requested (pad hd.least.val out'.val).length ∧
            PairInv num IA IB s' (H ++ [.above (.unit rq (out.val.drop hd.len.val)),
              .down (.unit hd.requested (pad hd.least.val out'.val))])) ∧
        ∀ (now : U64), okT now → ∀ f : N, PairInv num IA IB s (H ++ [.above (.request rq),
          .down (.request hd.requested), .unsent f, .up (.never f)])) ∧
      ∀ f, o = .Never f → ∀ (now : U64), okT now →
        PairInv num IA IB s (H ++ [.above (.request rq), .up (.never f)]) := by
  obtain ⟨h₁, h₂, i₁, i₂, mg⟩ := inv
  cases rq with
  | First r =>
    obtain ⟨o, e, k, kn⟩ := hA.header r i₁
    refine ⟨o, by simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.header, e], fun hd ho => ?_, fun f ho now ht => ?_⟩
    · obtain ⟨bd, bl, k, ku⟩ := k hd ho
      refine ⟨le_max_of_le_left bd, le_max_of_le_left bl, fun now ht out hl hsz => ?_, fun now ht f => ?_⟩
      · obtain ⟨s', out', ew, l', d', sd', j'⟩ := k now ht out hl hsz
        refine ⟨{ s with first := s' }, out', by
          simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.wrap, ew],
          l', d', sd', _, h₂, j', i₂, ?_⟩
        simpa [Ev.lift, Asked.lift, Item.lift] using
          Merge.first [.above (.unit r (out.val.drop hd.len.val)),
            .down (.unit hd.requested (pad hd.least.val out'.val))] mg (by simp)
      · refine ⟨_, h₂, ku now ht f, i₂, ?_⟩
        simpa [Ev.lift, Asked.lift, Item.lift, Told.lift] using
          Merge.first [.above (.request r), .down (.request hd.requested), .unsent f,
            .up (.never f)] mg (by simp)
    · refine ⟨_, h₂, kn f ho now ht, i₂, ?_⟩
      simpa [Ev.lift, Asked.lift, Told.lift] using
        Merge.first [.above (.request r), .up (.never f)] mg (by simp)
  | Second r =>
    obtain ⟨o, e, k, kn⟩ := hB.header r i₂
    refine ⟨o, by simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.header, e], fun hd ho => ?_, fun f ho now ht => ?_⟩
    · obtain ⟨bd, bl, k, ku⟩ := k hd ho
      refine ⟨le_max_of_le_right bd, le_max_of_le_right bl, fun now ht out hl hsz => ?_, fun now ht f => ?_⟩
      · obtain ⟨s', out', ew, l', d', sd', j'⟩ := k now ht out hl hsz
        refine ⟨{ s with second := s' }, out', by
          simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.wrap, ew],
          l', d', sd', h₁, _, i₁, j', ?_⟩
        simpa [Ev.lift, Asked.lift, Item.lift] using
          Merge.second [.above (.unit r (out.val.drop hd.len.val)),
            .down (.unit hd.requested (pad hd.least.val out'.val))] mg (by simp)
      · refine ⟨h₁, _, i₁, ku now ht f, ?_⟩
        simpa [Ev.lift, Asked.lift, Item.lift, Told.lift] using
          Merge.second [.above (.request r), .down (.request hd.requested), .unsent f,
            .up (.never f)] mg (by simp)
    · refine ⟨h₁, _, i₁, kn f ho now ht, ?_⟩
      simpa [Ev.lift, Asked.lift, Told.lift] using
        Merge.second [.above (.request r), .up (.never f)] mg (by simp)

theorem pair_want (hA : Lawful la a₁ bA back u₁ IA szA szD okT dA)
    (hB : Lawful lb a₂ bB back u₂ IB szB szD okT dB)
    {s : layer.Pair A B Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA Ab₂ Ur₂ Rq₂ Rd N KB Rq₂}
    {H : List (Ev Bl (layer.Either Ab₁ Ab₂) (layer.Either Rq₁ Rq₂) (layer.Either Ur₁ Ur₂) Rd
      (layer.PairRefusal Bl Rf) (layer.Either Q₁ Q₂) (layer.Either X₁ X₂) N)}
    (now : U64) (ht : okT now) (rq : layer.Either Rq₁ Rq₂) (inv : PairInv num IA IB s H) :
    ∃ s', (pairT num lb la).LayerInst.want s now rq = ok s' ∧ PairInv num IA IB s' H := by
  obtain ⟨h₁, h₂, i₁, i₂, mg⟩ := inv
  cases rq with
  | First r =>
    obtain ⟨s', e, j⟩ := hA.want now ht r i₁
    exact ⟨{ s with first := s' }, by
      simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.want, e],
      h₁, h₂, j, i₂, mg⟩
  | Second r =>
    obtain ⟨s', e, j⟩ := hB.want now ht r i₂
    exact ⟨{ s with second := s' }, by
      simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.want, e],
      h₁, h₂, i₁, j, mg⟩

theorem pair_wake (hA : Lawful la a₁ bA back u₁ IA szA szD okT dA)
    (hB : Lawful lb a₂ bB back u₂ IB szB szD okT dB)
    {s : layer.Pair A B Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA Ab₂ Ur₂ Rq₂ Rd N KB Rq₂}
    {H : List (Ev Bl (layer.Either Ab₁ Ab₂) (layer.Either Rq₁ Rq₂) (layer.Either Ur₁ Ur₂) Rd
      (layer.PairRefusal Bl Rf) (layer.Either Q₁ Q₂) (layer.Either X₁ X₂) N)}
    (inv : PairInv num IA IB s H) : ∃ w, (pairT num lb la).LayerInst.wake s = ok w := by
  obtain ⟨h₁, h₂, i₁, i₂, -⟩ := inv
  obtain ⟨w₁, e₁⟩ := hA.wake i₁
  obtain ⟨w₂, e₂⟩ := hB.wake i₂
  by_cases c : w₁.val < w₂.val
  · exact ⟨w₁, by
      simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.wake,
        e₁, e₂, c]⟩
  · exact ⟨w₂, by
      simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.wake,
        e₁, e₂, c]⟩

theorem pair_prepare (hA : Lawful la a₁ bA back u₁ IA szA szD okT dA)
    (hB : Lawful lb a₂ bB back u₂ IB szB szD okT dB)
    {s : layer.Pair A B Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA Ab₂ Ur₂ Rq₂ Rd N KB Rq₂}
    {H : List (Ev Bl (layer.Either Ab₁ Ab₂) (layer.Either Rq₁ Rq₂) (layer.Either Ur₁ Ur₂) Rd
      (layer.PairRefusal Bl Rf) (layer.Either Q₁ Q₂) (layer.Either X₁ X₂) N)}
    (now : U64) (ht : okT now) (inv : PairInv num IA IB s H) :
    ∃ o s' H', (pairT num lb la).LayerInst.prepare s now = ok (o, s') ∧
      GrownOnly (PairInside la lb dA dB s now) (callTime now) H H' ∧ PairInv num IA IB s' H' ∧
      ∀ hd, o = some hd → hd.len.val ≤ max bA bB ∧ szD hd.requested hd.len.val ∧
        (∀ out : Slice U8, out.length = hd.len.val →
          ∃ s'' out', (pairT num lb la).LayerInst.emit s' now out = ok (s'', out') ∧
            out'.length = hd.len.val ∧
            PairInv num IA IB s'' (H' ++ [.down (.unit hd.requested out'.val)])) ∧
        (∀ f : N, ∃ s'', (pairT num lb la).LayerInst.unsent s' now f = ok s'' ∧
          PairInv num IA IB s'' (H' ++ [.down (.request hd.requested), .unsent f])) ∧
        (∃ s'', (pairT num lb la).LayerInst.deferred s' now = ok s'' ∧
          PairInv num IA IB s'' (H' ++ [.deferred (callTime now)])) := by
  obtain ⟨h₁, h₂, i₁, i₂, mg⟩ := inv
  -- An output of the first layer, written by its `emit`, dropped by its `unsent`,
  -- or marked waiting by its `deferred`.
  have viaFirst : ∀ (s₀ : layer.Pair A B Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA Ab₂ Ur₂ Rq₂ Rd N KB Rq₂)
      (hd : layer.Header Rd) (g₁ : List (Ev Bl Ab₁ Rq₁ Ur₁ Rd Rf Q₁ X₁ N))
      (g₂ : List (Ev Bl Ab₂ Rq₂ Ur₂ Rd Rf Q₂ X₂ N))
      (H₀ : List (Ev Bl (layer.Either Ab₁ Ab₂) (layer.Either Rq₁ Rq₂) (layer.Either Ur₁ Ur₂) Rd
        (layer.PairRefusal Bl Rf) (layer.Either Q₁ Q₂) (layer.Either X₁ X₂) N)),
      IB s₀.second g₂ → Merge num s.first_number s.second_number H₀ g₁ g₂ →
      s₀.first_number = s.first_number →
      s₀.second_number = s.second_number → s₀.turn = .First →
      (∀ out : Slice U8, out.length = hd.len.val → ∃ s'' out',
        la.LayerInst.emit s₀.first now out = ok (s'', out') ∧
        out'.length = hd.len.val ∧ IA s'' (g₁ ++ [.down (.unit hd.requested out'.val)])) →
      (∀ f : N, ∃ s'', la.LayerInst.unsent s₀.first now f = ok s'' ∧
        IA s'' (g₁ ++ [.down (.request hd.requested), .unsent f])) →
      (∃ s'', la.LayerInst.deferred s₀.first now = ok s'' ∧
        IA s'' (g₁ ++ [.deferred (callTime now)])) →
      (∀ out : Slice U8, out.length = hd.len.val →
        ∃ s'' out', (pairT num lb la).LayerInst.emit s₀ now out = ok (s'', out') ∧
          out'.length = hd.len.val ∧
          PairInv num IA IB s'' (H₀ ++ [.down (.unit hd.requested out'.val)])) ∧
      (∀ f : N, ∃ s'', (pairT num lb la).LayerInst.unsent s₀ now f = ok s'' ∧
        PairInv num IA IB s'' (H₀ ++ [.down (.request hd.requested), .unsent f])) ∧
      (∃ s'', (pairT num lb la).LayerInst.deferred s₀ now = ok s'' ∧
        PairInv num IA IB s'' (H₀ ++ [.deferred (callTime now)])) := by
    intro s₀ hd g₁ g₂ H₀ i₂' mg n1 n2 tu ke ku kd
    refine ⟨fun out hl => ?_, fun f => ?_, ?_⟩
    · obtain ⟨t', out', ee, l', j'⟩ := ke out hl
      refine ⟨{ s₀ with first := t', turn := .Second }, out', ?_, l', _, g₂, j', i₂', ?_⟩
      · simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.emit, tu, ee]
      · simpa [n1, n2, Ev.lift, Item.lift] using
          Merge.first [.down (.unit hd.requested out'.val)] mg (by simp)
    · obtain ⟨t', eu, j'⟩ := ku f
      refine ⟨{ s₀ with first := t', turn := .Second }, ?_, _, g₂, j', i₂', ?_⟩
      · simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.unsent, tu, eu]
      · simpa [n1, n2, Ev.lift, Item.lift] using
          Merge.first [.down (.request hd.requested), .unsent f] mg (by simp)
    · obtain ⟨t', ed, j'⟩ := kd
      refine ⟨{ s₀ with first := t', turn := .Second }, ?_, _, g₂, j', i₂', ?_⟩
      · simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.deferred, tu, ed]
      · simpa [n1, n2, Ev.lift] using Merge.first [.deferred (callTime now)] mg (by simp)
  have viaSecond : ∀ (s₀ : layer.Pair A B Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA Ab₂ Ur₂ Rq₂ Rd N KB Rq₂)
      (hd : layer.Header Rd) (g₁ : List (Ev Bl Ab₁ Rq₁ Ur₁ Rd Rf Q₁ X₁ N))
      (g₂ : List (Ev Bl Ab₂ Rq₂ Ur₂ Rd Rf Q₂ X₂ N))
      (H₀ : List (Ev Bl (layer.Either Ab₁ Ab₂) (layer.Either Rq₁ Rq₂) (layer.Either Ur₁ Ur₂) Rd
        (layer.PairRefusal Bl Rf) (layer.Either Q₁ Q₂) (layer.Either X₁ X₂) N)),
      IA s₀.first g₁ → Merge num s.first_number s.second_number H₀ g₁ g₂ →
      s₀.first_number = s.first_number →
      s₀.second_number = s.second_number → s₀.turn = .Second →
      (∀ out : Slice U8, out.length = hd.len.val → ∃ s'' out',
        lb.LayerInst.emit s₀.second now out = ok (s'', out') ∧
        out'.length = hd.len.val ∧ IB s'' (g₂ ++ [.down (.unit hd.requested out'.val)])) →
      (∀ f : N, ∃ s'', lb.LayerInst.unsent s₀.second now f = ok s'' ∧
        IB s'' (g₂ ++ [.down (.request hd.requested), .unsent f])) →
      (∃ s'', lb.LayerInst.deferred s₀.second now = ok s'' ∧
        IB s'' (g₂ ++ [.deferred (callTime now)])) →
      (∀ out : Slice U8, out.length = hd.len.val →
        ∃ s'' out', (pairT num lb la).LayerInst.emit s₀ now out = ok (s'', out') ∧
          out'.length = hd.len.val ∧
          PairInv num IA IB s'' (H₀ ++ [.down (.unit hd.requested out'.val)])) ∧
      (∀ f : N, ∃ s'', (pairT num lb la).LayerInst.unsent s₀ now f = ok s'' ∧
        PairInv num IA IB s'' (H₀ ++ [.down (.request hd.requested), .unsent f])) ∧
      (∃ s'', (pairT num lb la).LayerInst.deferred s₀ now = ok s'' ∧
        PairInv num IA IB s'' (H₀ ++ [.deferred (callTime now)])) := by
    intro s₀ hd g₁ g₂ H₀ i₁' mg n1 n2 tu ke ku kd
    refine ⟨fun out hl => ?_, fun f => ?_, ?_⟩
    · obtain ⟨t', out', ee, l', j'⟩ := ke out hl
      refine ⟨{ s₀ with second := t', turn := .First }, out', ?_, l', g₁, _, i₁', j', ?_⟩
      · simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.emit, tu, ee]
      · simpa [n1, n2, Ev.lift, Item.lift] using
          Merge.second [.down (.unit hd.requested out'.val)] mg (by simp)
    · obtain ⟨t', eu, j'⟩ := ku f
      refine ⟨{ s₀ with second := t', turn := .First }, ?_, g₁, _, i₁', j', ?_⟩
      · simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.unsent, tu, eu]
      · simpa [n1, n2, Ev.lift, Item.lift] using
          Merge.second [.down (.request hd.requested), .unsent f] mg (by simp)
    · obtain ⟨t', ed, j'⟩ := kd
      refine ⟨{ s₀ with second := t', turn := .First }, ?_, g₁, _, i₁', j', ?_⟩
      · simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.deferred, tu, ed]
      · simpa [n1, n2, Ev.lift] using Merge.second [.deferred (callTime now)] mg (by simp)
  cases ht' : s.turn with
  | First =>
    obtain ⟨o₁, s₁, h₁', ep₁, g₁, j₁, k₁⟩ := hA.prepare now ht i₁
    obtain ⟨H₁, gH₁, mg₁⟩ := mg.grown_first g₁
    have gH₁ := gH₁.mono (P' := PairInside la lb dA dB s now) fun p => Or.inl ⟨ht', Or.inl p⟩
    cases o₁ with
    | some hd₁ =>
      refine ⟨some hd₁, { s with first := s₁, turn := .First }, H₁, ?_, gH₁, ⟨_, h₂, j₁, i₂, mg₁⟩, ?_⟩
      · simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.prepare, ht', ep₁]
      · rintro hd ⟨⟩
        obtain ⟨bd, sd, ke, ku, kd⟩ := k₁ hd₁ rfl
        exact ⟨le_max_of_le_left bd, sd, viaFirst _ hd₁ _ _ _ i₂ mg₁ rfl rfl rfl ke ku kd⟩
    | none =>
      obtain ⟨o₂, s₂, h₂', ep₂, g₂, j₂, k₂⟩ := hB.prepare now ht i₂
      obtain ⟨H₂, gH₂, mg₂⟩ := mg₁.grown_second g₂
      have gH₂ := gH₂.mono (P' := PairInside la lb dA dB s now) fun p =>
        Or.inl ⟨ht', Or.inr ⟨s₁, ep₁, p⟩⟩
      cases o₂ with
      | none =>
        refine ⟨none, { s with first := s₁, second := s₂, turn := .First }, H₂, ?_,
          gH₁.trans gH₂, ⟨_, _, j₁, j₂, mg₂⟩, fun hd h => by cases h⟩
        simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.prepare, ht', ep₁, ep₂]
      | some hd₂ =>
        refine ⟨some hd₂, { s with first := s₁, second := s₂, turn := .Second }, H₂, ?_,
          gH₁.trans gH₂, ⟨_, _, j₁, j₂, mg₂⟩, ?_⟩
        · simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.prepare, ht', ep₁, ep₂]
        · rintro hd ⟨⟩
          obtain ⟨bd, sd, ke, ku, kd⟩ := k₂ hd₂ rfl
          exact ⟨le_max_of_le_right bd, sd, viaSecond _ hd₂ _ _ _ j₁ mg₂ rfl rfl rfl ke ku kd⟩
  | Second =>
    obtain ⟨o₂, s₂, h₂', ep₂, g₂, j₂, k₂⟩ := hB.prepare now ht i₂
    obtain ⟨H₂, gH₂, mg₂⟩ := mg.grown_second g₂
    have gH₂ := gH₂.mono (P' := PairInside la lb dA dB s now) fun p => Or.inr ⟨ht', Or.inl p⟩
    cases o₂ with
    | some hd₂ =>
      refine ⟨some hd₂, { s with second := s₂, turn := .Second }, H₂, ?_, gH₂, ⟨h₁, _, i₁, j₂, mg₂⟩, ?_⟩
      · simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.prepare, ht', ep₂]
      · rintro hd ⟨⟩
        obtain ⟨bd, sd, ke, ku, kd⟩ := k₂ hd₂ rfl
        exact ⟨le_max_of_le_right bd, sd, viaSecond _ hd₂ _ _ _ i₁ mg₂ rfl rfl rfl ke ku kd⟩
    | none =>
      obtain ⟨o₁, s₁, h₁', ep₁, g₁, j₁, k₁⟩ := hA.prepare now ht i₁
      obtain ⟨H₁, gH₁, mg₁⟩ := mg₂.grown_first g₁
      have gH₁ := gH₁.mono (P' := PairInside la lb dA dB s now) fun p =>
        Or.inr ⟨ht', Or.inr ⟨s₂, ep₂, p⟩⟩
      cases o₁ with
      | none =>
        refine ⟨none, { s with first := s₁, second := s₂, turn := .Second }, H₁, ?_,
          gH₂.trans gH₁, ⟨_, _, j₁, j₂, mg₁⟩, fun hd h => by cases h⟩
        simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.prepare, ht', ep₁, ep₂]
      | some hd₁ =>
        refine ⟨some hd₁, { s with first := s₁, second := s₂, turn := .First }, H₁, ?_,
          gH₂.trans gH₁, ⟨_, _, j₁, j₂, mg₁⟩, ?_⟩
        · simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.prepare, ht', ep₁, ep₂]
        · rintro hd ⟨⟩
          obtain ⟨bd, sd, ke, ku, kd⟩ := k₁ hd₁ rfl
          exact ⟨le_max_of_le_left bd, sd, viaFirst _ hd₁ _ _ _ j₂ mg₁ rfl rfl rfl ke ku kd⟩

/-- A pair is lawful when both its layers are, refusing with refusals read
by one relation, and the number of every record from below can be read. -/
theorem pair_lawful (hA : Lawful la a₁ bA back u₁ IA szA szD okT dA)
    (hB : Lawful lb a₂ bB back u₂ IB szB szD okT dB)
    (total : ∀ x, ∃ n, num.protocol x = ok n) :
    Lawful (pairT num lb la)
      (pairApi (Bl := Bl) (Ab₁ := Ab₁) (Rf := Rf) (Ur₁ := Ur₁) (Rq₁ := Rq₁) (Rd := Rd)
        (Ab₂ := Ab₂) (Ur₂ := Ur₂) (Rq₂ := Rq₂) a₁ a₂)
      (max bA bB) (pairBack back) (pairBackUp u₁ u₂) (PairInv num IA IB)
      (pairSized szA szB) szD okT (PairInside la lb dA dB) where
  arrive now ht b inv := pair_arrive hA hB total now ht b inv
  pull now ht inv := pair_pull hA hB now ht inv
  call now ht q ha inv := pair_call hA hB now ht q ha inv
  header rq inv := pair_header hA hB rq inv
  want now ht rq inv := pair_want hA hB now ht rq inv
  prepare now ht inv := pair_prepare hA hB now ht inv
  unblocked := by
    intro s H ⟨h₁, h₂, i₁, i₂, mg⟩
    obtain ⟨s₁, e₁, i₁'⟩ := hA.unblocked i₁
    obtain ⟨s₂, e₂, i₂'⟩ := hB.unblocked i₂
    exact ⟨{ s with first := s₁, second := s₂ },
      by simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.unblocked, e₁, e₂],
      h₁, h₂, i₁', i₂', mg⟩
  wake inv := pair_wake hA hB inv

/-- A pair takes a refusal of what it handed up: `Pair::refused` gives it to
the layer it names, which handed up the record it holds. -/
theorem pair_answers
    (hA : Lawful la a₁ bA back u₁ IA szA szD okT dA) (hB : Lawful lb a₂ bB back u₂ IB szB szD okT dB)
    (aA : Answers la u₁ IA okT) (aB : Answers lb u₂ IB okT)
    (total : ∀ x, ∃ n, num.protocol x = ok n) :
    Answers (pairT num lb la) (pairBackUp u₁ u₂) (PairInv num IA IB) okT where
  refused := by
    intro s H s' now ht b x why inv ea hb
    obtain ⟨h₁, h₂, i₁, i₂, mg⟩ := inv
    obtain ⟨n, en⟩ := total b
    by_cases c1 : n = s.first_number
    · obtain ⟨x₁, s₁, e₁, -, -⟩ := hA.arrive now ht b i₁
      cases x₁ with
      | Done =>
        simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.arrive,
          en, c1, e₁] at ea
      | Refused w =>
        simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.arrive,
          en, c1, e₁] at ea
      | Held =>
        simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.arrive,
          en, c1, e₁] at ea
      | Up y =>
        simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.arrive,
          en, c1, e₁] at ea
        obtain ⟨rfl, rfl⟩ := ea
        cases why with
        | First w =>
          obtain ⟨s₂, er, j₂⟩ := aA.refused now ht b y w i₁ e₁ hb
          refine ⟨{ s with first := s₂ }, ?_, _, h₂, j₂, i₂, ?_⟩
          · simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.refused,
              er]
          · simpa [Ev.lift, Told.lift, Asked.lift] using Merge.first
              [.below b, .up (.record y), .above (.refusal w)]
              mg (fun b' hm => by simp at hm; rw [hm, en, c1])
        | Second w => exact absurd hb (by simp [pairBackUp])
    by_cases c2 : n = s.second_number
    · have c1' : ¬ s.second_number = s.first_number := c2 ▸ c1
      obtain ⟨x₂, s₂, e₂, -, -⟩ := hB.arrive now ht b i₂
      cases x₂ with
      | Done =>
        simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.arrive,
          en, c2, c1', e₂] at ea
      | Refused w =>
        simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.arrive,
          en, c2, c1', e₂] at ea
      | Held =>
        simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.arrive,
          en, c2, c1', e₂] at ea
      | Up y =>
        simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.arrive,
          en, c2, c1', e₂] at ea
        obtain ⟨rfl, rfl⟩ := ea
        cases why with
        | Second w =>
          obtain ⟨s₃, er, j₃⟩ := aB.refused now ht b y w i₂ e₂ hb
          refine ⟨{ s with second := s₃ }, ?_, h₁, _, i₁, j₃, ?_⟩
          · simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.refused,
              er]
          · simpa [Ev.lift, Told.lift, Asked.lift] using Merge.second
              [.below b, .up (.record y), .above (.refusal w)]
              mg (fun b' hm => by simp at hm; rw [hm, en, c2]; exact ⟨rfl, c1'⟩)
        | First w => exact absurd hb (by simp [pairBackUp])
    · simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.arrive,
        en, c1, c2] at ea
  pulled := by
    intro s H s' now ht x why inv ep hb
    obtain ⟨h₁, h₂, i₁, i₂, mg⟩ := inv
    obtain ⟨p₁, t₁, e₁, j₁⟩ := hA.pull now ht i₁
    cases p₁ with
    | Up a =>
      simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.pull, e₁] at ep
      obtain ⟨rfl, rfl⟩ := ep
      cases why with
      | First w =>
        obtain ⟨t₂, er, j₂⟩ := aA.pulled now ht a w i₁ e₁ hb
        refine ⟨{ s with first := t₂ }, by simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.refused, er], _, h₂, j₂, i₂, ?_⟩
        simpa [Ev.lift, Told.lift, Asked.lift] using
          Merge.first [.up (.record a), .above (.refusal w)] mg (by simp)
      | Second w => exact absurd hb (by simp [pairBackUp])
    | Taken => simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.pull, e₁] at ep
    | Nothing =>
      simp only [pulled, List.append_nil] at j₁
      obtain ⟨p₂, t₂, e₂, j₂⟩ := hB.pull now ht i₂
      cases p₂ with
      | Up b =>
        simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.pull, e₁, e₂] at ep
        obtain ⟨rfl, rfl⟩ := ep
        cases why with
        | Second w =>
          obtain ⟨t₃, er, j₃⟩ := aB.pulled now ht b w i₂ e₂ hb
          refine ⟨{ s with first := t₁, second := t₃ }, by simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.refused, er], h₁, _, j₁,
            j₃, ?_⟩
          simpa [Ev.lift, Told.lift, Asked.lift] using
            Merge.second [.up (.record b), .above (.refusal w)] mg (by simp)
        | First w => exact absurd hb (by simp [pairBackUp])
      | Taken => simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.pull, e₁, e₂] at ep
      | Nothing => simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.pull, e₁, e₂] at ep

/-- A pair pads nothing behind its header when neither of its layers
does. -/
theorem pair_padsNothing (pA : PadsNothing la (fun t => ∃ h, IA t h))
    (pB : PadsNothing lb (fun t => ∃ h, IB t h)) :
    PadsNothing (pairT num lb la) (fun t => ∃ H, PairInv num IA IB t H) := by
  rintro s rq hd ⟨H, h₁, h₂, i₁, i₂, -⟩ e
  cases rq with
  | First r =>
    exact pA s.first r hd ⟨h₁, i₁⟩ (by
      simpa [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.header] using e)
  | Second r =>
    exact pB s.second r hd ⟨h₂, i₂⟩ (by
      simpa [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.header] using e)

end Pair

/-! ## Every state the calls bring a join to -/

section ReachJoin

variable {S Bl Ab Rq Rd Rf Ur Q A N K : Type}

open Classical in
/-- The times of the deferrals a call of kind `k` at `now` from `s` made: a
`deferred` call's own, at `now`; for a call that runs `prepare`, the one a
join made inside it, when it did (`inside s now`); none for any other call. -/
noncomputable def CallKind.made (inside : S → U64 → Prop) (s : S) (now : U64) : CallKind → List Nat
  | .plain => []
  | .prepares => if inside s now then [callTime now] else []
  | .defers => [callTime now]

section Made

variable {inside : S → U64 → Prop} {s : S} {now : U64}
  {h h' xs : List (Ev Bl Ab Rq Ur Rd Rf Q A N)}

@[simp] theorem deferreds_answer (a : layer.Arrival Ab Rf) :
    deferreds (answer (Bl := Bl) (Rq := Rq) (Ur := Ur) (Rd := Rd) (Q := Q) (A := A) (N := N) a) = [] := by
  cases a <;> rfl

@[simp] theorem deferreds_pulled (p : layer.Pulled Ab) :
    deferreds (pulled (Bl := Bl) (Rq := Rq) (Ur := Ur) (Rd := Rd) (Rf := Rf) (Q := Q) (A := A) (N := N)
      p) = [] := by
  cases p <;> rfl

theorem made_plain (hx : deferreds xs = []) :
    deferreds (h ++ xs) ⊆ deferreds h ++ CallKind.plain.made inside s now := by
  simp [hx, CallKind.made]

theorem made_prepares (g : GrownOnly (inside s now) (callTime now) h h') (hx : deferreds xs = []) :
    deferreds (h' ++ xs) ⊆ deferreds h ++ CallKind.prepares.made inside s now := by
  intro n hn
  simp only [deferreds_append, hx, List.append_nil] at hn
  rcases g.deferreds_sub n hn with hn | ⟨rfl, p⟩
  · exact List.mem_append_left _ hn
  · exact List.mem_append_right _ (by simp [CallKind.made, p])

theorem made_defers (g : GrownOnly (inside s now) (callTime now) h h') :
    deferreds (h' ++ [.deferred (callTime now)]) ⊆ deferreds h ++ CallKind.defers.made inside s now := by
  intro n hn
  simp only [deferreds_append, deferreds_cons, asDeferred_deferred, deferreds_nil,
    List.mem_append] at hn
  rcases hn with hn | hn
  · rcases g.deferreds_sub n hn with hn | ⟨rfl, -⟩
    · exact List.mem_append_left _ hn
    · exact List.mem_append_right _ (by simp [CallKind.made])
  · exact List.mem_append_right _ (by simpa [CallKind.made, Option.toList] using hn)

end Made

/-- One call at a time the invariant admits (`okT`), on a lawful layer that
takes refusals of what it handed up, keeps its invariant; what crossed
grows, and every deferral it gains is one the call made (`CallKind.made`). -/
theorem Lawful.oneCall {m : layer.Takes S Bl Ab Rf Ur Rq Rd N K} {api : Api S Q A} {bound : Nat}
    {back : Rf → Bl → Prop} {backUp : Ur → Ab → Prop}
    {Inv : S → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
    {sized : Rq → Nat → Prop} {sizedDown : Rd → Nat → Prop} {okT : U64 → Prop}
    {inside : S → U64 → Prop}
    (hm : Lawful m api bound back backUp Inv sized sizedDown okT inside)
    (ha : Answers m backUp Inv okT) {now : U64} (hn : okT now) {s s' : S} {k : CallKind}
    (call : OneCall m api backUp sized now s s' k) {h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)}
    (i : Inv s h) :
    ∃ h', h <+: h' ∧ deferreds h' ⊆ deferreds h ++ k.made inside s now ∧ Inv s' h' := by
  cases call with
  | arrive e hne =>
    obtain ⟨a, s', e', -, j⟩ := hm.arrive now hn _ i
    rw [e] at e'
    simp only [ok.injEq, Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    rcases j with ⟨ls, j, -⟩ | ⟨-, j⟩
    · refine ⟨_, (by simp only [List.append_assoc]; exact List.prefix_append _ _), ?_, j hne⟩
      simp only [List.append_assoc]
      exact made_plain (by simp)
    · exact ⟨_, (List.prefix_append _ _), made_plain (by simp), j⟩
  | refused ea hb er =>
    obtain ⟨s₂, er', j⟩ := ha.refused now hn _ _ _ i ea hb
    rw [er] at er'
    simp only [ok.injEq] at er'
    subst er'
    exact ⟨_, (List.prefix_append _ _), made_plain (by simp), j⟩
  | pull e =>
    obtain ⟨p, s', e', j⟩ := hm.pull now hn i
    rw [e] at e'
    simp only [ok.injEq, Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    exact ⟨_, (List.prefix_append _ _), made_plain (by simp), j⟩
  | pulledRefused ep hb er =>
    obtain ⟨s₂, er', j⟩ := ha.pulled now hn _ _ i ep hb
    rw [er] at er'
    simp only [ok.injEq] at er'
    subst er'
    exact ⟨_, (List.prefix_append _ _), made_plain (by simp), j⟩
  | release ea er =>
    obtain ⟨a, s', e', -, j⟩ := hm.arrive now hn _ i
    rw [ea] at e'
    simp only [ok.injEq, Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    rcases j with ⟨ls, -, k⟩ | ⟨c, -⟩
    · obtain ⟨s'', er', j'⟩ := (k rfl).drop
      rw [er] at er'
      simp only [ok.injEq] at er'
      subst er'
      refine ⟨_, (by simp only [List.append_assoc]; exact List.prefix_append _ _), ?_, j'⟩
      simp only [List.append_assoc]
      exact made_plain (by simp [answer])
    · cases c
  | heldRefused ea eh hb ek er =>
    obtain ⟨a, s', e', -, j⟩ := hm.arrive now hn _ i
    rw [ea] at e'
    simp only [ok.injEq, Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    rcases j with ⟨ls, -, k⟩ | ⟨c, -⟩
    · obtain ⟨o, eo, ko⟩ := (k rfl).held
      rw [eh] at eo
      simp only [ok.injEq] at eo
      subst eo
      obtain ⟨-, kr⟩ := ko _ rfl
      obtain ⟨k', ek', s'', er', j'⟩ := kr _ hb
      rw [ek] at ek'
      simp only [ok.injEq] at ek'
      subst ek'
      rw [er] at er'
      simp only [ok.injEq] at er'
      subst er'
      refine ⟨_, (by simp only [List.append_assoc]; exact List.prefix_append _ _), ?_, j'⟩
      simp only [List.append_assoc]
      exact made_plain (by simp [answer])
    · cases c
  | call ha' e =>
    obtain ⟨x, s', e', j⟩ := hm.call now hn _ ha' i
    rw [e] at e'
    simp only [ok.injEq, Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    exact ⟨_, (List.prefix_append _ _), made_plain (by simp), j⟩
  | want e =>
    obtain ⟨s', e', j⟩ := hm.want now hn _ i
    rw [e] at e'
    simp only [ok.injEq] at e'
    subst e'
    exact ⟨_, (List.prefix_refl _), by simp [CallKind.made], j⟩
  | prepare e =>
    obtain ⟨o, s', h', e', g, j, -⟩ := hm.prepare now hn i
    rw [e] at e'
    simp only [ok.injEq, Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    exact ⟨_, g.grown.isPrefix, by simpa using made_prepares (xs := []) g rfl, j⟩
  | emit ep hl ee =>
    obtain ⟨o, s', h', e', g, -, k⟩ := hm.prepare now hn i
    rw [ep] at e'
    simp only [ok.injEq, Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    obtain ⟨-, -, k, -, -⟩ := k _ rfl
    obtain ⟨s'', out', ee', -, j⟩ := k _ hl
    rw [ee] at ee'
    simp only [ok.injEq, Prod.mk.injEq] at ee'
    obtain ⟨rfl, rfl⟩ := ee'
    exact ⟨_, g.grown.isPrefix.trans (List.prefix_append _ _), made_prepares g (by simp), j⟩
  | unsent ep eu =>
    obtain ⟨o, s', h', e', g, -, k⟩ := hm.prepare now hn i
    rw [ep] at e'
    simp only [ok.injEq, Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    obtain ⟨-, -, -, k, -⟩ := k _ rfl
    obtain ⟨s'', eu', j⟩ := k _
    rw [eu] at eu'
    simp only [ok.injEq] at eu'
    subst eu'
    exact ⟨_, g.grown.isPrefix.trans (List.prefix_append _ _), made_prepares g (by simp), j⟩
  | deferred ep ed =>
    obtain ⟨o, s', h', e', g, -, k⟩ := hm.prepare now hn i
    rw [ep] at e'
    simp only [ok.injEq, Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    obtain ⟨-, -, -, -, k⟩ := k _ rfl
    obtain ⟨s'', ed', j⟩ := k
    rw [ed] at ed'
    simp only [ok.injEq] at ed'
    subst ed'
    exact ⟨_, g.grown.isPrefix.trans (List.prefix_append _ _), made_defers g, j⟩
  | wrap eh hl hsz ew =>
    obtain ⟨o, eh', k, -⟩ := hm.header _ i
    rw [eh] at eh'
    simp only [ok.injEq] at eh'
    subst eh'
    obtain ⟨-, -, k, -⟩ := k _ rfl
    obtain ⟨s', out', ew', -, -, -, j⟩ := k now hn _ hl hsz
    rw [ew] at ew'
    simp only [ok.injEq, Prod.mk.injEq] at ew'
    obtain ⟨rfl, rfl⟩ := ew'
    exact ⟨_, (List.prefix_append _ _), made_plain (by simp), j⟩

/-- A lawful layer that takes refusals of what it handed up keeps its
invariant in every state the calls bring it to. -/
theorem Lawful.reach {m : layer.Takes S Bl Ab Rf Ur Rq Rd N K} {api : Api S Q A} {bound : Nat}
    {back : Rf → Bl → Prop} {backUp : Ur → Ab → Prop}
    {Inv : S → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
    {sized : Rq → Nat → Prop} {sizedDown : Rd → Nat → Prop}
    {inside : S → U64 → Prop}
    (hm : Lawful m api bound back backUp Inv sized sizedDown (fun _ => True) inside)
    (ha : Answers m backUp Inv (fun _ => True)) {s₀ s : S} (run : Reach m api backUp s₀ sized s)
    {h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} (i : Inv s₀ h) : ∃ h', Inv s h' :=
  run.oneCall (P := fun s => ∃ h', Inv s h') ⟨h, i⟩ fun _ _ ⟨_, j⟩ c =>
    let ⟨h', _, _, j'⟩ := hm.oneCall ha trivial c j
    ⟨h', j'⟩

/-- `PadsNothing` on the states related to some log and what crossed, as
the joins read it. -/
theorem PadsNothing.ofRel {E : Type} {m : layer.Takes S Bl Ab Rf Ur Rq Rd N K}
    {Rel : S → List E → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
    (p : PadsNothing m (fun t => ∃ l h, Rel t l h)) :
    PadsNothing m (fun t => ∃ h, ∃ l, Rel t l h) :=
  fun s rq hd ⟨h, l, r⟩ e => p s rq hd ⟨l, h, r⟩ e

end ReachJoin

section Whole

variable {E₁ B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ E₄ B₄ U₄ W₄ D₄ N : Type}

/-- Two parts joined by calls, each meeting its own RFC spec: each part's
log is allowed by its own RFC spec, took exactly what crossed its sides,
read, and made exactly what it handed over, and the parts are linked. -/
structure Joined {Bl Ab Ab' Rq Rq' Rd Rf Ur Ur' Q A Q' A' : Type} (r₁ : Rfc E₁ B₁ U₁ W₁ D₁)
    (rd₁ : Reading B₁ U₁ W₁ D₁ (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf))
    (r₂ : Rfc E₂ B₂ U₂ W₂ D₂)
    (rd₂ : Reading B₂ U₂ W₂ D₂ (Took Ab N) (Told Ab' A' N) (Asked Rq' Ur' Q') (Item Rq Ur))
    (l₁ : List E₁) (h₁ : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) (l₂ : List E₂)
    (h₂ : List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N)) : Prop where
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
    (rd : Reading B₁ U₁ W₁ D₁ (Took Bl N) (Told Ab A N) (Asked Rq (layer.PairRefusal Ab Rf') Q)
      (Item Rd Rf))
    (r₃ : Rfc E₃ B₃ U₃ W₃ D₃)
    (rd₃ : Reading B₃ U₃ W₃ D₃ (Took Ab N) (Told Ab₁ X₃ N) (Asked Rq₁ Ur₁ Q₃) (Item Rq Rf'))
    (r₄ : Rfc E₄ B₄ U₄ W₄ D₄)
    (rd₄ : Reading B₄ U₄ W₄ D₄ (Took Ab N) (Told Ab₂ X₄ N) (Asked Rq₂ Ur₂ Q₄) (Item Rq Rf'))
    (num : layer.Routed Ab) (n₁ n₂ : U8) (l : List E₁)
    (h : List (Ev Bl Ab Rq (layer.PairRefusal Ab Rf') Rd Rf Q A N)) (l₃ : List E₃)
    (h₃ : List (Ev Ab Ab₁ Rq₁ Ur₁ Rq Rf' Q₃ X₃ N)) (l₄ : List E₄)
    (h₄ : List (Ev Ab Ab₂ Rq₂ Ur₂ Rq Rf' Q₄ X₄ N))
    (H : List (Ev Ab (layer.Either Ab₁ Ab₂) (layer.Either Rq₁ Rq₂) (layer.Either Ur₁ Ur₂) Rq
      (layer.PairRefusal Ab Rf') (layer.Either Q₃ Q₄) (layer.Either X₃ X₄) N)) : Prop where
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
    {rd₁ : Reading B₁ U₁ W₁ D₁ (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)}
    {r₂ : Rfc E₂ B₂ U₂ W₂ D₂}
    {rd₂ : Reading B₂ U₂ W₂ D₂ (Took Ab N) (Told Ab' A' N) (Asked Rq' Ur' Q') (Item Rq Ur)}
    {l₁ : List E₁} {h₁ : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} {l₂ : List E₂}
    {h₂ : List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N)} (j : Joined r₁ rd₁ r₂ rd₂ l₁ h₁ l₂ h₂) :
    (l₂.flatMap r₂.below = tookBelow rd₂ [] h₂ ∧
      List.Forall₂ rd₁.up ((came h₂).map Took.told) (r₁.madeUp l₁)) ∧
    (l₁.flatMap r₁.above = tookAbove rd₁ [] h₁ ∧ aboves h₁ = (downs h₂).map Item.asked ∧
      List.Forall₂ rd₂.down (downs h₂) (r₂.madeDown l₂)) := by
  refine ⟨⟨j.upper.below, ?_⟩, ⟨j.lower.above, j.linked.down, j.upper.down⟩⟩
  rw [← j.linked.up]; exact j.lower.up

variable {L U Bl Ab Ab' Rq Rq' Rd Rf Ur Ur' Q A Q' A' N KL KU : Type}

/-- **Two layers chained.** A lower and an upper layer, each meeting its own
RFC spec, the upper refusing with refusals the lower reads by the same
relation, chained: every state the calls bring the chain to, from two layers
just built, has the two parts joined. -/
theorem chain_reach_joined {lo : layer.Takes L Bl Ab Rf Ur Rq Rd N KL}
    {up : layer.Takes U Ab Ab' Ur Ur' Rq' Rq N KU} {api₁ : Api L Q A} {api₂ : Api U Q' A'}
    {r₁ : Rfc E₁ B₁ U₁ W₁ D₁}
    {rd₁ : Reading B₁ U₁ W₁ D₁ (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)}
    {r₂ : Rfc E₂ B₂ U₂ W₂ D₂}
    {rd₂ : Reading B₂ U₂ W₂ D₂ (Took Ab N) (Told Ab' A' N) (Asked Rq' Ur' Q') (Item Rq Ur)}
    {b₁ b₂ : Nat} {back : Rf → Bl → Prop} {backM : Ur → Ab → Prop} {backU : Ur' → Ab' → Prop}
    {Rel₁ : L → List E₁ → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
    {Rel₂ : U → List E₂ → List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N) → Prop}
    {szU : Rq' → Nat → Prop} {szM : Rq → Nat → Prop} {szD : Rd → Nat → Prop}
    (m₁ : MeetsRfc lo api₁ r₁ rd₁ b₁ back backM Rel₁ szM szD)
    (m₂ : MeetsRfc up api₂ r₂ rd₂ b₂ backM backU Rel₂ szU szM)
    (p₂ : PadsNothing up (fun t => ∃ l h, Rel₂ t l h)) (hb : b₁ + b₂ ≤ Usize.max)
    {s₀ s : layer.Chain L U Bl Ab Rf Ur Rq Rd N KL Ab' Ur' Rq' Rq N KU Rq'}
    (run : Reach (chainT up lo) (chainApi (L := L) (Bl := Bl) (Rf := Rf) (Rd := Rd) api₂) backU
      s₀ szU s)
    (start₁ : Rel₁ s₀.lower [] []) (start₂ : Rel₂ s₀.upper [] []) :
    ∃ l₁ h₁ l₂ h₂, Rel₁ s.lower l₁ h₁ ∧ Rel₂ s.upper l₂ h₂ ∧
      Joined r₁ rd₁ r₂ rd₂ l₁ h₁ l₂ h₂ := by
  have hc := chain_lawful m₁.lawful m₁.answers m₂.lawful p₂.ofRel hb
  have ha := chain_answers m₁.lawful m₁.answers m₂.lawful m₂.answers
  obtain ⟨H, h₁, h₂, ⟨l₁, rel₁⟩, ⟨l₂, rel₂⟩, lk, -⟩ :=
    hc.reach ha run (h := []) ⟨[], [], ⟨[], start₁⟩, ⟨[], start₂⟩, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl,
      rfl, Or.inl rfl, List.Subset.refl _, List.Subset.refl _⟩
  exact ⟨l₁, h₁, l₂, h₂, rel₁, rel₂, m₁.kept rel₁, m₂.kept rel₂, lk⟩

variable {A₀ B₀ Ab₁ Ab₂ Rq₁ Rq₂ Rf' Ur₁ Ur₂ Q₃ X₃ Q₄ X₄ KA KB : Type}

/-- **A layer under a pair.** A lower layer and two upper layers side by
side over it, each meeting its own RFC spec, the two upper layers refusing
with refusals the lower reads by one relation: every state the calls bring
`Chain lower (Pair first second)` to, from layers just built, has the three
parts joined, each upper layer having been offered exactly the records whose
number is its own (`Merge.arrivals_first`, `Merge.arrivals_second`). -/
theorem chain_pair_reach_joined
    {lo : layer.Takes L Bl Ab Rf (layer.PairRefusal Ab Rf') Rq Rd N KL}
    {la : layer.Takes A₀ Ab Ab₁ Rf' Ur₁ Rq₁ Rq N KA} {lb : layer.Takes B₀ Ab Ab₂ Rf' Ur₂ Rq₂ Rq N KB}
    {api : Api L Q A} {a₃ : Api A₀ Q₃ X₃} {a₄ : Api B₀ Q₄ X₄}
    {num : layer.Routed Ab} {r : Rfc E₁ B₁ U₁ W₁ D₁}
    {rd : Reading B₁ U₁ W₁ D₁ (Took Bl N) (Told Ab A N) (Asked Rq (layer.PairRefusal Ab Rf') Q)
      (Item Rd Rf)}
    {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
    {rd₃ : Reading B₃ U₃ W₃ D₃ (Took Ab N) (Told Ab₁ X₃ N) (Asked Rq₁ Ur₁ Q₃) (Item Rq Rf')}
    {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
    {rd₄ : Reading B₄ U₄ W₄ D₄ (Took Ab N) (Told Ab₂ X₄ N) (Asked Rq₂ Ur₂ Q₄) (Item Rq Rf')}
    {b b₃ b₄ : Nat} {back : Rf → Bl → Prop} {backT : Rf' → Ab → Prop}
    {u₃ : Ur₁ → Ab₁ → Prop} {u₄ : Ur₂ → Ab₂ → Prop}
    {Rel : L → List E₁ → List (Ev Bl Ab Rq (layer.PairRefusal Ab Rf') Rd Rf Q A N) → Prop}
    {Rel₃ : A₀ → List E₃ → List (Ev Ab Ab₁ Rq₁ Ur₁ Rq Rf' Q₃ X₃ N) → Prop}
    {Rel₄ : B₀ → List E₄ → List (Ev Ab Ab₂ Rq₂ Ur₂ Rq Rf' Q₄ X₄ N) → Prop}
    {sz₃ : Rq₁ → Nat → Prop} {sz₄ : Rq₂ → Nat → Prop} {szM : Rq → Nat → Prop} {szD : Rd → Nat → Prop}
    (m : MeetsRfc lo api r rd b back (pairBack backT) Rel szM szD)
    (m₃ : MeetsRfc la a₃ r₃ rd₃ b₃ backT u₃ Rel₃ sz₃ szM)
    (m₄ : MeetsRfc lb a₄ r₄ rd₄ b₄ backT u₄ Rel₄ sz₄ szM)
    (p₃ : PadsNothing la (fun t => ∃ l h, Rel₃ t l h))
    (p₄ : PadsNothing lb (fun t => ∃ l h, Rel₄ t l h))
    (total : ∀ x, ∃ n, num.protocol x = ok n) (hb : b + max b₃ b₄ ≤ Usize.max)
    {s₀ s : layer.Chain L (layer.Pair A₀ B₀ Ab Ab₁ Rf' Ur₁ Rq₁ Rq N KA Ab₂ Ur₂ Rq₂ Rq N KB Rq₂) Bl Ab Rf
      (layer.PairRefusal Ab Rf') Rq Rd N KL (layer.Either Ab₁ Ab₂) (layer.Either Ur₁ Ur₂)
      (layer.Either Rq₁ Rq₂) Rq N (layer.Either KA KB) (layer.Either Rq₁ Rq₂)}
    (run : Reach (chainT (pairT num lb la) lo)
      (chainApi (L := L) (Bl := Bl) (Rf := Rf) (Rd := Rd) (pairApi a₃ a₄))
      (pairBackUp u₃ u₄) s₀ (pairSized sz₃ sz₄) s)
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
        rfl, rfl, Or.inl rfl, List.Subset.refl _, List.Subset.refl _⟩
  exact ⟨l, h, l₃, h₃, l₄, h₄, H, rel, rel₃, rel₄, m.kept rel, m₃.kept rel₃, m₄.kept rel₄, lk, mg⟩

variable {L₂ Ab' Rq₀ Q₂ A₂ KL₂ : Type}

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
theorem stack_reach_joined {l₁ : layer.Takes L Bl Ab Rf Ur Rq Rd N KL}
    {l₂ : layer.Takes L₂ Ab Ab' Ur (layer.PairRefusal Ab' Rf') Rq₀ Rq N KL₂}
    {u₁ : layer.Takes A₀ Ab' Ab₁ Rf' Ur₁ Rq₁ Rq₀ N KA} {u₂ : layer.Takes B₀ Ab' Ab₂ Rf' Ur₂ Rq₂ Rq₀ N KB}
    {api₁ : Api L Q A} {api₂ : Api L₂ Q₂ A₂} {a₃ : Api A₀ Q₃ X₃} {a₄ : Api B₀ Q₄ X₄}
    {num : layer.Routed Ab'}
    {r₁ : Rfc E₁ B₁ U₁ W₁ D₁}
    {rd₁ : Reading B₁ U₁ W₁ D₁ (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)}
    {r₂ : Rfc E₂ B₂ U₂ W₂ D₂}
    {rd₂ : Reading B₂ U₂ W₂ D₂ (Took Ab N) (Told Ab' A₂ N) (Asked Rq₀ (layer.PairRefusal Ab' Rf') Q₂)
      (Item Rq Ur)}
    {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
    {rd₃ : Reading B₃ U₃ W₃ D₃ (Took Ab' N) (Told Ab₁ X₃ N) (Asked Rq₁ Ur₁ Q₃) (Item Rq₀ Rf')}
    {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
    {rd₄ : Reading B₄ U₄ W₄ D₄ (Took Ab' N) (Told Ab₂ X₄ N) (Asked Rq₂ Ur₂ Q₄) (Item Rq₀ Rf')}
    {b₁ b₂ b₃ b₄ : Nat} {back : Rf → Bl → Prop} {bk₁ : Ur → Ab → Prop} {bk₂ : Rf' → Ab' → Prop}
    {u₃ : Ur₁ → Ab₁ → Prop} {u₄ : Ur₂ → Ab₂ → Prop}
    {Rel₁ : L → List E₁ → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
    {Rel₂ : L₂ → List E₂ → List (Ev Ab Ab' Rq₀ (layer.PairRefusal Ab' Rf') Rq Ur Q₂ A₂ N) → Prop}
    {Rel₃ : A₀ → List E₃ → List (Ev Ab' Ab₁ Rq₁ Ur₁ Rq₀ Rf' Q₃ X₃ N) → Prop}
    {Rel₄ : B₀ → List E₄ → List (Ev Ab' Ab₂ Rq₂ Ur₂ Rq₀ Rf' Q₄ X₄ N) → Prop}
    {sz₃ : Rq₁ → Nat → Prop} {sz₄ : Rq₂ → Nat → Prop} {sz₂ : Rq₀ → Nat → Prop}
    {sz₁ : Rq → Nat → Prop} {sz₀ : Rd → Nat → Prop}
    (m₁ : MeetsRfc l₁ api₁ r₁ rd₁ b₁ back bk₁ Rel₁ sz₁ sz₀)
    (m₂ : MeetsRfc l₂ api₂ r₂ rd₂ b₂ bk₁ (pairBack bk₂) Rel₂ sz₂ sz₁)
    (m₃ : MeetsRfc u₁ a₃ r₃ rd₃ b₃ bk₂ u₃ Rel₃ sz₃ sz₂)
    (m₄ : MeetsRfc u₂ a₄ r₄ rd₄ b₄ bk₂ u₄ Rel₄ sz₄ sz₂)
    (p₂ : PadsNothing l₂ (fun t => ∃ l h, Rel₂ t l h))
    (p₃ : PadsNothing u₁ (fun t => ∃ l h, Rel₃ t l h))
    (p₄ : PadsNothing u₂ (fun t => ∃ l h, Rel₄ t l h))
    (total : ∀ x, ∃ n, num.protocol x = ok n) (hb : b₁ + (b₂ + max b₃ b₄) ≤ Usize.max)
    {s₀ s}
    (run : Reach (chainT (chainT (pairT num u₂ u₁) l₂) l₁)
      (chainApi (L := L) (Bl := Bl) (Rf := Rf) (Rd := Rd)
        (chainApi (L := L₂) (Bl := Ab) (Rf := Ur) (Rd := Rq) (pairApi a₃ a₄)))
      (pairBackUp u₃ u₄) s₀ (pairSized sz₃ sz₄) s)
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
      eb, ev, ed, -, -, -⟩, lk₁, -⟩ :=
    hc.reach ha run (h := []) ⟨[], [], ⟨[], start₁⟩,
        ⟨[], [], ⟨[], start₂⟩, ⟨[], [], ⟨[], start₃⟩, ⟨[], start₄⟩, .nil⟩, ⟨rfl, rfl⟩, rfl, rfl,
          rfl, rfl, rfl, Or.inl rfl, List.Subset.refl _, List.Subset.refl _⟩,
        ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, Or.inl rfl, List.Subset.refl _, List.Subset.refl _⟩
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
theorem iface_reach_joined {l₁ : layer.Takes L Bl Ab Rf Ur Rq Rd N KL}
    {l₂ : layer.Takes L₂ Ab Ab' Ur (layer.PairRefusal Ab' Rf') Rq₀ Rq N KL₂}
    {u₁ : layer.Takes A₀ Ab' Ab₁ Rf' Ur₁ Rq₁ Rq₀ N KA} {u₂ : layer.Takes B₀ Ab' Ab₂ Rf' Ur₂ Rq₂ Rq₀ N KB}
    {api₁ : Api L Q A} {api₂ : Api L₂ Q₂ A₂} {a₃ : Api A₀ Q₃ X₃} {a₄ : Api B₀ Q₄ X₄}
    {num : layer.Routed Ab'}
    {r₁ : Rfc E₁ B₁ U₁ W₁ D₁}
    {rd₁ : Reading B₁ U₁ W₁ D₁ (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)}
    {r₂ : Rfc E₂ B₂ U₂ W₂ D₂}
    {rd₂ : Reading B₂ U₂ W₂ D₂ (Took Ab N) (Told Ab' A₂ N) (Asked Rq₀ (layer.PairRefusal Ab' Rf') Q₂)
      (Item Rq Ur)}
    {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
    {rd₃ : Reading B₃ U₃ W₃ D₃ (Took Ab' N) (Told Ab₁ X₃ N) (Asked Rq₁ Ur₁ Q₃) (Item Rq₀ Rf')}
    {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
    {rd₄ : Reading B₄ U₄ W₄ D₄ (Took Ab' N) (Told Ab₂ X₄ N) (Asked Rq₂ Ur₂ Q₄) (Item Rq₀ Rf')}
    {b₁ b₂ b₃ b₄ : Nat} {back : Rf → Bl → Prop} {bk₁ : Ur → Ab → Prop} {bk₂ : Rf' → Ab' → Prop}
    {u₃ : Ur₁ → Ab₁ → Prop} {u₄ : Ur₂ → Ab₂ → Prop}
    {Rel₁ : L → List E₁ → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
    {Rel₂ : L₂ → List E₂ → List (Ev Ab Ab' Rq₀ (layer.PairRefusal Ab' Rf') Rq Ur Q₂ A₂ N) → Prop}
    {Rel₃ : A₀ → List E₃ → List (Ev Ab' Ab₁ Rq₁ Ur₁ Rq₀ Rf' Q₃ X₃ N) → Prop}
    {Rel₄ : B₀ → List E₄ → List (Ev Ab' Ab₂ Rq₂ Ur₂ Rq₀ Rf' Q₄ X₄ N) → Prop}
    {sz₃ : Rq₁ → Nat → Prop} {sz₄ : Rq₂ → Nat → Prop} {sz₂ : Rq₀ → Nat → Prop}
    {sz₁ : Rq → Nat → Prop} {sz₀ : Rd → Nat → Prop}
    (m₁ : MeetsRfc l₁ api₁ r₁ rd₁ b₁ back bk₁ Rel₁ sz₁ sz₀)
    (m₂ : MeetsRfc l₂ api₂ r₂ rd₂ b₂ bk₁ (pairBack bk₂) Rel₂ sz₂ sz₁)
    (m₃ : MeetsRfc u₁ a₃ r₃ rd₃ b₃ bk₂ u₃ Rel₃ sz₃ sz₂)
    (m₄ : MeetsRfc u₂ a₄ r₄ rd₄ b₄ bk₂ u₄ Rel₄ sz₄ sz₂)
    (p₂ : PadsNothing l₂ (fun t => ∃ l h, Rel₂ t l h))
    (p₃ : PadsNothing u₁ (fun t => ∃ l h, Rel₃ t l h))
    (p₄ : PadsNothing u₂ (fun t => ∃ l h, Rel₄ t l h))
    (nh₁ : ∀ t now b t', l₁.arrive t now b ≠ ok (.Held, t'))
    (total : ∀ x, ∃ n, num.protocol x = ok n) (hb : b₁ + b₂ + max b₃ b₄ ≤ Usize.max)
    {s₀ s}
    (run : Reach (chainT (pairT num u₂ u₁) (chainT l₂ l₁))
      (chainApi (L := layer.Chain L L₂ Bl Ab Rf Ur Rq Rd N KL Ab' (layer.PairRefusal Ab' Rf') Rq₀ Rq
        N KL₂ Rq₀) (Bl := Bl) (Rf := Rf) (Rd := Rd) (pairApi a₃ a₄))
      (pairBackUp u₃ u₄) s₀ (pairSized sz₃ sz₄) s)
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
  obtain ⟨_, hC', H, ⟨h₁, h₂, ⟨g₁, rel₁⟩, ⟨g₂, rel₂⟩, lk₁, -, -, -, eu, ea, eh₁, -, -⟩,
      ⟨h₃, h₄, ⟨g₃, rel₃⟩, ⟨g₄, rel₄⟩, mg⟩, lk, -, -, -, -, -, -⟩ :=
    hc.reach ha run (h := []) ⟨[], [], ⟨[], [], ⟨[], start₁⟩, ⟨[], start₂⟩, ⟨rfl, rfl⟩, rfl, rfl,
        rfl, rfl, rfl, Or.inl rfl, List.Subset.refl _, List.Subset.refl _⟩, ⟨[], [], ⟨[], start₃⟩, ⟨[], start₄⟩, .nil⟩, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl,
        rfl, Or.inl rfl, List.Subset.refl _, List.Subset.refl _⟩
  refine ⟨g₁, h₁, g₂, h₂, g₃, h₃, g₄, h₄, H, rel₁, rel₂, rel₃, rel₄,
    ⟨m₁.kept rel₁, m₂.kept rel₂, lk₁⟩,
    ⟨m₂.kept rel₂, m₃.kept rel₃, m₄.kept rel₄, ⟨?_, ea.symm.trans lk.down⟩, mg⟩⟩
  have nl : losts hC' = [] := by
    rcases eh₁ with e | ⟨⟨t, n, b, t', e⟩, -⟩
    · exact e
    · exact absurd e (nh₁ t n b t')
  rw [← eu, outs_of_losts _ nl, lk.up]

/-! ## Compositional liveness: wake deadlines, quiet `Finished`, and `pull` progress -/

/-- A chain's `wake` is the minimum of its two layers' wakes, so it wakes
strictly before every unrecoverable deadline of EITHER layer's RFC spec. -/
theorem chain_wake_deadlines {lo : layer.Takes L Bl Ab Rf Ur Rq Rd N KL}
    {up : layer.Takes U Ab Ab' Ur Ur' Rq' Rq N KU} {api₁ : Api L Q A} {api₂ : Api U Q' A'}
    {r₁ : Rfc E₁ B₁ U₁ W₁ D₁}
    {rd₁ : Reading B₁ U₁ W₁ D₁ (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)}
    {r₂ : Rfc E₂ B₂ U₂ W₂ D₂}
    {rd₂ : Reading B₂ U₂ W₂ D₂ (Took Ab N) (Told Ab' A' N) (Asked Rq' Ur' Q') (Item Rq Ur)}
    {b₁ b₂ : Nat} {back : Rf → Bl → Prop} {backM : Ur → Ab → Prop} {backU : Ur' → Ab' → Prop}
    {Rel₁ : L → List E₁ → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
    {Rel₂ : U → List E₂ → List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N) → Prop}
    {szU : Rq' → Nat → Prop} {szM : Rq → Nat → Prop} {szD : Rd → Nat → Prop}
    (m₁ : MeetsRfc lo api₁ r₁ rd₁ b₁ back backM Rel₁ szM szD)
    (m₂ : MeetsRfc up api₂ r₂ rd₂ b₂ backM backU Rel₂ szU szM)
    {s : layer.Chain L U Bl Ab Rf Ur Rq Rd N KL Ab' Ur' Rq' Rq N KU Rq'}
    {l₁ h₁ l₂ h₂} (rel₁ : Rel₁ s.lower l₁ h₁) (rel₂ : Rel₂ s.upper l₂ h₂) :
    ∃ w : U64, (chainT up lo).LayerInst.wake s = ok w ∧
      (r₁.Recoverable l₁ (r₁.latest l₁) → ∀ t, ¬ r₁.Recoverable l₁ t → w.val ≠ U64.max ∧ w.val < t) ∧
      (r₂.Recoverable l₂ (r₂.latest l₂) → ∀ t, ¬ r₂.Recoverable l₂ t → w.val ≠ U64.max ∧ w.val < t) := by
  obtain ⟨w₁, e₁, hw₁⟩ := m₁.wake rel₁
  obtain ⟨w₂, e₂, hw₂⟩ := m₂.wake rel₂
  have hb₁ : w₁.val ≤ U64.max := by have := w₁.hmax; simp [U64.max, U64.numBits] at *; omega
  have hb₂ : w₂.val ≤ U64.max := by have := w₂.hmax; simp [U64.max, U64.numBits] at *; omega
  by_cases c : w₁.val < w₂.val
  · refine ⟨w₁, by simp [layer.Chain.Insts.Fictionet_coreLayerLayer.wake, e₁, e₂, c], hw₁, ?_⟩
    intro hr t hnr
    obtain ⟨hne, hlt⟩ := hw₂ hr t hnr
    exact ⟨by omega, by omega⟩
  · refine ⟨w₂, by simp [layer.Chain.Insts.Fictionet_coreLayerLayer.wake, e₁, e₂, c], ?_, hw₂⟩
    intro hr t hnr
    obtain ⟨hne, hlt⟩ := hw₁ hr t hnr
    exact ⟨by omega, by omega⟩

/-- A pair's `wake` is the minimum of its two layers' wakes, so it wakes
strictly before every unrecoverable deadline of EITHER layer's RFC spec. -/
theorem pair_wake_deadlines
    {la : layer.Takes A₀ Ab Ab₁ Rf' Ur₁ Rq₁ Rq N KA}
    {lb : layer.Takes B₀ Ab Ab₂ Rf' Ur₂ Rq₂ Rq N KB}
    {a₃ : Api A₀ Q₃ X₃} {a₄ : Api B₀ Q₄ X₄} {num : layer.Routed Ab}
    {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
    {rd₃ : Reading B₃ U₃ W₃ D₃ (Took Ab N) (Told Ab₁ X₃ N) (Asked Rq₁ Ur₁ Q₃) (Item Rq Rf')}
    {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
    {rd₄ : Reading B₄ U₄ W₄ D₄ (Took Ab N) (Told Ab₂ X₄ N) (Asked Rq₂ Ur₂ Q₄) (Item Rq Rf')}
    {b₃ b₄ : Nat} {backT : Rf' → Ab → Prop} {u₃ : Ur₁ → Ab₁ → Prop} {u₄ : Ur₂ → Ab₂ → Prop}
    {Rel₃ : A₀ → List E₃ → List (Ev Ab Ab₁ Rq₁ Ur₁ Rq Rf' Q₃ X₃ N) → Prop}
    {Rel₄ : B₀ → List E₄ → List (Ev Ab Ab₂ Rq₂ Ur₂ Rq Rf' Q₄ X₄ N) → Prop}
    {sz₃ : Rq₁ → Nat → Prop} {sz₄ : Rq₂ → Nat → Prop} {szM : Rq → Nat → Prop}
    (m₃ : MeetsRfc la a₃ r₃ rd₃ b₃ backT u₃ Rel₃ sz₃ szM)
    (m₄ : MeetsRfc lb a₄ r₄ rd₄ b₄ backT u₄ Rel₄ sz₄ szM)
    {s : layer.Pair A₀ B₀ Ab Ab₁ Rf' Ur₁ Rq₁ Rq N KA Ab₂ Ur₂ Rq₂ Rq N KB Rq₂}
    {l₃ h₃ l₄ h₄} (rel₃ : Rel₃ s.first l₃ h₃) (rel₄ : Rel₄ s.second l₄ h₄) :
    ∃ w : U64, (pairT num lb la).LayerInst.wake s = ok w ∧
      (r₃.Recoverable l₃ (r₃.latest l₃) → ∀ t, ¬ r₃.Recoverable l₃ t → w.val ≠ U64.max ∧ w.val < t) ∧
      (r₄.Recoverable l₄ (r₄.latest l₄) → ∀ t, ¬ r₄.Recoverable l₄ t → w.val ≠ U64.max ∧ w.val < t) := by
  obtain ⟨w₁, e₁, hw₁⟩ := m₃.wake rel₃
  obtain ⟨w₂, e₂, hw₂⟩ := m₄.wake rel₄
  have hb₁ : w₁.val ≤ U64.max := by have := w₁.hmax; simp [U64.max, U64.numBits] at *; omega
  have hb₂ : w₂.val ≤ U64.max := by have := w₂.hmax; simp [U64.max, U64.numBits] at *; omega
  by_cases c : w₁.val < w₂.val
  · refine ⟨w₁, by
      simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.wake,
        e₁, e₂, c], hw₁, ?_⟩
    intro hr t hnr
    obtain ⟨hne, hlt⟩ := hw₂ hr t hnr
    exact ⟨by omega, by omega⟩
  · refine ⟨w₂, by
      simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.wake,
        e₁, e₂, c], ?_, hw₂⟩
    intro hr t hnr
    obtain ⟨hne, hlt⟩ := hw₁ hr t hnr
    exact ⟨by omega, by omega⟩

/-- A quiet pair (`prepare = none`, `wake = U64.max`, `pull = .Nothing`)
finishes BOTH layers' RFC logs (whenever each is recoverable). -/
theorem pair_quiet_finished
    {la : layer.Takes A₀ Ab Ab₁ Rf' Ur₁ Rq₁ Rq N KA}
    {lb : layer.Takes B₀ Ab Ab₂ Rf' Ur₂ Rq₂ Rq N KB}
    {a₃ : Api A₀ Q₃ X₃} {a₄ : Api B₀ Q₄ X₄} {num : layer.Routed Ab}
    {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
    {rd₃ : Reading B₃ U₃ W₃ D₃ (Took Ab N) (Told Ab₁ X₃ N) (Asked Rq₁ Ur₁ Q₃) (Item Rq Rf')}
    {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
    {rd₄ : Reading B₄ U₄ W₄ D₄ (Took Ab N) (Told Ab₂ X₄ N) (Asked Rq₂ Ur₂ Q₄) (Item Rq Rf')}
    {b₃ b₄ : Nat} {backT : Rf' → Ab → Prop} {u₃ : Ur₁ → Ab₁ → Prop} {u₄ : Ur₂ → Ab₂ → Prop}
    {Rel₃ : A₀ → List E₃ → List (Ev Ab Ab₁ Rq₁ Ur₁ Rq Rf' Q₃ X₃ N) → Prop}
    {Rel₄ : B₀ → List E₄ → List (Ev Ab Ab₂ Rq₂ Ur₂ Rq Rf' Q₄ X₄ N) → Prop}
    {sz₃ : Rq₁ → Nat → Prop} {sz₄ : Rq₂ → Nat → Prop} {szM : Rq → Nat → Prop}
    (m₃ : MeetsRfc la a₃ r₃ rd₃ b₃ backT u₃ Rel₃ sz₃ szM)
    (m₄ : MeetsRfc lb a₄ r₄ rd₄ b₄ backT u₄ Rel₄ sz₄ szM)
    {s s' s'' : layer.Pair A₀ B₀ Ab Ab₁ Rf' Ur₁ Rq₁ Rq N KA Ab₂ Ur₂ Rq₂ Rq N KB Rq₂}
    {now w : U64} {l₃ h₃ l₄ h₄} (rel₃ : Rel₃ s.first l₃ h₃) (rel₄ : Rel₄ s.second l₄ h₄)
    (hprep : (pairT num lb la).LayerInst.prepare s now = ok (none, s'))
    (hwake : (pairT num lb la).LayerInst.wake s' = ok w) (hmax : w.val = U64.max)
    (hpull : (pairT num lb la).pull s' now = ok (.Nothing, s'')) :
    ∃ es₃ es₄, Rel₃ s'.first (l₃ ++ es₃) h₃ ∧ Rel₄ s'.second (l₄ ++ es₄) h₄ ∧
      (r₃.Recoverable (l₃ ++ es₃) (r₃.latest (l₃ ++ es₃)) → r₃.Finished (l₃ ++ es₃)) ∧
      (r₄.Recoverable (l₄ ++ es₄) (r₄.latest (l₄ ++ es₄)) → r₄.Finished (l₄ ++ es₄)) := by
  obtain ⟨o₃, s₃', es₃, ep₃, r₃', -, -, hn₃⟩ := m₃.prepare now rel₃
  obtain ⟨o₄, s₄', es₄, ep₄, r₄', -, -, hn₄⟩ := m₄.prepare now rel₄
  have hparts : o₃ = none ∧ o₄ = none ∧ s'.first = s₃' ∧ s'.second = s₄' := by
    cases ht : s.turn <;>
      simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.prepare,
        ht, ep₃, ep₄] at hprep
    · cases o₃ with
      | some _ => simp at hprep
      | none =>
        cases o₄ with
        | some _ => simp at hprep
        | none => simp at hprep; obtain ⟨rfl⟩ := hprep; exact ⟨rfl, rfl, rfl, rfl⟩
    · cases o₄ with
      | some _ => simp at hprep
      | none =>
        cases o₃ with
        | some _ => simp at hprep
        | none => simp at hprep; obtain ⟨rfl⟩ := hprep; exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨rfl, rfl, hf, hs⟩ := hparts
  obtain ⟨w₃, ew₃, -⟩ := m₃.wake r₃'
  obtain ⟨w₄, ew₄, -⟩ := m₄.wake r₄'
  have hwboth : w₃.val = U64.max ∧ w₄.val = U64.max := by
    have hb₃ : w₃.val ≤ U64.max := by have := w₃.hmax; simp [U64.max, U64.numBits] at *; omega
    have hb₄ : w₄.val ≤ U64.max := by have := w₄.hmax; simp [U64.max, U64.numBits] at *; omega
    simp only [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.wake,
      hf, hs, ew₃, ew₄] at hwake
    by_cases c : w₃.val < w₄.val
    · simp [c] at hwake; subst hwake; omega
    · simp [c] at hwake; subst hwake; omega
  obtain ⟨p₃, t₃, -, epu₃, -⟩ := m₃.pull now r₃'
  obtain ⟨p₄, t₄, -, epu₄, -⟩ := m₄.pull now r₄'
  have hpboth : p₃ = .Nothing ∧ p₄ = .Nothing := by
    simp only [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.pull,
      hf, hs, epu₃] at hpull
    cases p₃ with
    | Up _ => simp at hpull
    | Taken => simp at hpull
    | Nothing =>
      simp only [epu₄] at hpull
      cases p₄ with
      | Up _ => simp at hpull
      | Taken => simp at hpull
      | Nothing => exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := hpboth
  refine ⟨es₃, es₄, hf ▸ r₃', hs ▸ r₄', ?_, ?_⟩
  · exact ((hn₃ rfl).2 ⟨t₃, epu₃⟩).2 w₃ ew₃ hwboth.1
  · exact ((hn₄ rfl).2 ⟨t₄, epu₄⟩).2 w₄ ew₄ hwboth.2

/-- A pair preserves well-founded `pull = .Taken` progress from its two layers,
directly from `MeetsRfc.progress` with no extra hypotheses. -/
theorem pair_pull_progress
    {la : layer.Takes A₀ Ab Ab₁ Rf' Ur₁ Rq₁ Rq N KA}
    {lb : layer.Takes B₀ Ab Ab₂ Rf' Ur₂ Rq₂ Rq N KB}
    {a₃ : Api A₀ Q₃ X₃} {a₄ : Api B₀ Q₄ X₄} {num : layer.Routed Ab}
    {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
    {rd₃ : Reading B₃ U₃ W₃ D₃ (Took Ab N) (Told Ab₁ X₃ N) (Asked Rq₁ Ur₁ Q₃) (Item Rq Rf')}
    {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
    {rd₄ : Reading B₄ U₄ W₄ D₄ (Took Ab N) (Told Ab₂ X₄ N) (Asked Rq₂ Ur₂ Q₄) (Item Rq Rf')}
    {b₃ b₄ : Nat} {backT : Rf' → Ab → Prop} {u₃ : Ur₁ → Ab₁ → Prop} {u₄ : Ur₂ → Ab₂ → Prop}
    {Rel₃ : A₀ → List E₃ → List (Ev Ab Ab₁ Rq₁ Ur₁ Rq Rf' Q₃ X₃ N) → Prop}
    {Rel₄ : B₀ → List E₄ → List (Ev Ab Ab₂ Rq₂ Ur₂ Rq Rf' Q₄ X₄ N) → Prop}
    {sz₃ : Rq₁ → Nat → Prop} {sz₄ : Rq₂ → Nat → Prop} {szM : Rq → Nat → Prop}
    (m₃ : MeetsRfc la a₃ r₃ rd₃ b₃ backT u₃ Rel₃ sz₃ szM)
    (m₄ : MeetsRfc lb a₄ r₄ rd₄ b₄ backT u₄ Rel₄ sz₄ szM) :
    ∃ rank : layer.Pair A₀ B₀ Ab Ab₁ Rf' Ur₁ Rq₁ Rq N KA Ab₂ Ur₂ Rq₂ Rq N KB Rq₂ → Nat,
      ∀ {s s'} (now : U64) {l₃ h₃ l₄ h₄}, Rel₃ s.first l₃ h₃ → Rel₄ s.second l₄ h₄ →
        (pairT num lb la).pull s now = ok (.Taken, s') → rank s' < rank s := by
  obtain ⟨rk₃, -, hrk₃_t, hrk₃_n, -, -, -, -⟩ := m₃.progress
  obtain ⟨rk₄, -, hrk₄_t, -, -, -, -, -⟩ := m₄.progress
  refine ⟨fun s => rk₃ s.first + rk₄ s.second, fun {s s'} now {l₃ h₃ l₄ h₄} rel₃ rel₄ ep => ?_⟩
  obtain ⟨p₃, t₃, -, ep₃, -⟩ := m₃.pull now rel₃
  simp only [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.pull,
    ep₃] at ep
  cases p₃ with
  | Up _ => simp at ep
  | Taken =>
    simp at ep; subst ep
    have hlt := hrk₃_t now t₃ rel₃ ep₃
    dsimp only; omega
  | Nothing =>
    obtain ⟨p₄, t₄, -, ep₄, -⟩ := m₄.pull now rel₄
    simp only [ep₄] at ep
    cases p₄ with
    | Up _ => simp at ep
    | Taken =>
      simp at ep; subst ep
      have hle := hrk₃_n now t₃ rel₃ ep₃
      have hlt := hrk₄_t now t₄ rel₄ ep₄
      dsimp only; omega
    | Nothing => simp at ep

/-- A quiescent chain whose combined `prepare` returns `none`, whose combined
`wake` is `U64.max`, and whose combined `pull` returns `.Nothing` finishes
BOTH layers' RFC logs (whenever each is recoverable), provided `prepare_through`
did not just drop an unsendable upper unit via `Sending::Never` without
re-polling `upper` (a known single-step limitation of `base/core/src/layer.rs:461-464`).
Both `lower.prepare = none` and the `Sending::Later` branch are handled
automatically without extra hypotheses. -/
theorem chain_quiet_finished {lo : layer.Takes L Bl Ab Rf Ur Rq Rd N KL}
    {up : layer.Takes U Ab Ab' Ur Ur' Rq' Rq N KU} {api₁ : Api L Q A} {api₂ : Api U Q' A'}
    {r₁ : Rfc E₁ B₁ U₁ W₁ D₁}
    {rd₁ : Reading B₁ U₁ W₁ D₁ (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)}
    {r₂ : Rfc E₂ B₂ U₂ W₂ D₂}
    {rd₂ : Reading B₂ U₂ W₂ D₂ (Took Ab N) (Told Ab' A' N) (Asked Rq' Ur' Q') (Item Rq Ur)}
    {b₁ b₂ : Nat} {back : Rf → Bl → Prop} {backM : Ur → Ab → Prop} {backU : Ur' → Ab' → Prop}
    {Rel₁ : L → List E₁ → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
    {Rel₂ : U → List E₂ → List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N) → Prop}
    {szU : Rq' → Nat → Prop} {szM : Rq → Nat → Prop} {szD : Rd → Nat → Prop}
    (m₁ : MeetsRfc lo api₁ r₁ rd₁ b₁ back backM Rel₁ szM szD)
    (m₂ : MeetsRfc up api₂ r₂ rd₂ b₂ backM backU Rel₂ szU szM)
    {s s' s'' : layer.Chain L U Bl Ab Rf Ur Rq Rd N KL Ab' Ur' Rq' Rq N KU Rq'}
    {now w : U64} {l₁ h₁ l₂ h₂}
    (rel₁ : Rel₁ s.lower l₁ h₁) (rel₂ : Rel₂ s.upper l₂ h₂)
    (hprep : (chainT up lo).LayerInst.prepare s now = ok (none, s'))
    (hwake : (chainT up lo).LayerInst.wake s' = ok w) (hmax : w.val = U64.max)
    (hpull : (chainT up lo).pull s' now = ok (.Nothing, s''))
    (hnoNever : ∀ s₁ unit s₂, lo.LayerInst.prepare s.lower now = ok (none, s₁) →
      up.LayerInst.prepare s.upper now = ok (some unit, s₂) →
      ∀ f, lo.LayerInst.header s₁ unit.requested ≠ ok (.Never f)) :
    ∃ es₁ es₂, Rel₁ s'.lower (l₁ ++ es₁) h₁ ∧ Rel₂ s'.upper (l₂ ++ es₂) h₂ ∧
      (r₁.Recoverable (l₁ ++ es₁) (r₁.latest (l₁ ++ es₁)) → r₁.Finished (l₁ ++ es₁)) ∧
      (r₂.Recoverable (l₂ ++ es₂) (r₂.latest (l₂ ++ es₂)) → r₂.Finished (l₂ ++ es₂)) := by
  obtain ⟨o₁, t₁, es₁, ep₁, r₁', -, -, hn₁⟩ := m₁.prepare now rel₁
  simp [layer.Chain.Insts.Fictionet_coreLayerLayer.prepare, layer.prepare_through, ep₁] at hprep
  cases o₁ with
  | some own => simp at hprep
  | none =>
    obtain ⟨o₂, t₂, es₂, ep₂, r₂', -, hs₂, hn₂⟩ := m₂.prepare now rel₂
    simp [ep₂] at hprep
    cases o₂ with
    | some unit =>
      obtain ⟨-, hszU, -, -, -, t₂d, es₂d, ed₂, r₂d, -, -⟩ := hs₂ unit rfl
      obtain ⟨so, ehd, -, hlater, -⟩ := m₁.header unit.requested r₁'
      simp [ehd] at hprep
      cases so with
      | Now outer =>
        cases hadd : outer.len + unit.len with
        | ret en => simp [hadd] at hprep; split at hprep <;> simp at hprep
        | vis _ _ => simp [hadd] at hprep
        | div => simp [hadd] at hprep
      | Never f => exact absurd ehd (hnoNever t₁ unit t₂ ep₁ ep₂ f)
      | Later =>
        obtain ⟨t₁w, esw, ewant, r₁w, -, -⟩ := m₁.want now unit.requested r₁'
        obtain ⟨o₁', t₁', es₁', ep₁', r₁'', -, -, -⟩ := m₁.prepare now r₁w
        simp [ewant, ed₂, layer.prepare_lower, ep₁'] at hprep
        cases o₁' with
        | some own => simp at hprep
        | none =>
          simp at hprep
          obtain ⟨-, rfl⟩ := hprep
          have hbusy := (hlater rfl now t₁w ewant (Or.inl ⟨s.lower, ep₁⟩)).2 t₁' ep₁'
          obtain ⟨w₁, ew₁, hne⟩ := hbusy
          obtain ⟨w₂, ew₂, -⟩ := m₂.wake r₂d.1
          have hb₁ : w₁.val ≤ U64.max := by have := w₁.hmax; simp [U64.max, U64.numBits] at *; omega
          have hb₂ : w₂.val ≤ U64.max := by have := w₂.hmax; simp [U64.max, U64.numBits] at *; omega
          simp [layer.Chain.Insts.Fictionet_coreLayerLayer.wake, ew₁, ew₂] at hwake
          by_cases c : w₁.val < w₂.val
          · simp [c] at hwake; subst hwake; exact absurd hmax hne
          · simp [c] at hwake; subst hwake; omega
    | none =>
      simp at hprep
      obtain ⟨-, rfl⟩ := hprep
      obtain ⟨w₁, ew₁, -⟩ := m₁.wake r₁'
      obtain ⟨w₂, ew₂, -⟩ := m₂.wake r₂'
      have hwboth : w₁.val = U64.max ∧ w₂.val = U64.max := by
        have hb₁ : w₁.val ≤ U64.max := by have := w₁.hmax; simp [U64.max, U64.numBits] at *; omega
        have hb₂ : w₂.val ≤ U64.max := by have := w₂.hmax; simp [U64.max, U64.numBits] at *; omega
        simp [layer.Chain.Insts.Fictionet_coreLayerLayer.wake, ew₁, ew₂] at hwake
        by_cases c : w₁.val < w₂.val
        · simp [c] at hwake; subst hwake; omega
        · simp [c] at hwake; subst hwake; omega
      obtain ⟨p₁, u₁, -, epu₁, -⟩ := m₁.pull now r₁'
      obtain ⟨p₂, u₂, -, epu₂, -⟩ := m₂.pull now r₂'
      have hpboth : p₁ = .Nothing ∧ p₂ = .Nothing := by
        simp [layer.Chain.Insts.Fictionet_coreLayerTakes.pull, layer.pull_through, epu₁] at hpull
        cases p₁ with
        | Up x =>
          obtain ⟨a₂, s₂', ea₂, hb₂, h2⟩ := m₂.lawful.arrive now trivial x ⟨_, r₂'⟩
          simp [ea₂] at hpull
          cases a₂ with
          | Done => simp at hpull
          | Up _ => simp at hpull
          | Held =>
            rcases h2 with ⟨_, _, hk₂⟩ | ⟨c, _⟩
            · obtain ⟨s₂'', er₂, -⟩ := (hk₂ rfl).drop
              simp [er₂] at hpull
            · cases c
          | Refused why =>
            obtain ⟨u₁', er₁, -⟩ := m₁.answers.pulled now trivial x why ⟨_, r₁'⟩ epu₁ hb₂
            simp [er₁] at hpull
        | Taken => simp at hpull
        | Nothing =>
          simp [epu₂] at hpull
          cases p₂ with
          | Up _ => simp at hpull
          | Taken => simp at hpull
          | Nothing => exact ⟨rfl, rfl⟩
      obtain ⟨rfl, rfl⟩ := hpboth
      exact ⟨es₁, es₂, r₁', r₂', ((hn₁ rfl).2 ⟨u₁, epu₁⟩).2 w₁ ew₁ hwboth.1,
        ((hn₂ rfl).2 ⟨u₂, epu₂⟩).2 w₂ ew₂ hwboth.2⟩

end Whole

#print axioms MeetsRfc.lawful
#print axioms MeetsRfc.answers
#print axioms chain_lawful
#print axioms chain_answers
#print axioms pair_lawful
#print axioms pair_answers
#print axioms Merge.arrivals_first
#print axioms Merge.arrivals_second
#print axioms Lawful.oneCall
#print axioms Lawful.reach
#print axioms Joined.rfc
#print axioms chain_reach_joined
#print axioms chain_pair_reach_joined
#print axioms stack_reach_joined
#print axioms iface_reach_joined
#print axioms chain_wake_deadlines
#print axioms pair_wake_deadlines
#print axioms pair_quiet_finished
#print axioms pair_pull_progress
#print axioms chain_quiet_finished

end Calls
end Machines
