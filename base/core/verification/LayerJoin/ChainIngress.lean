module
public import FictionetCore
public import LayerRfc
public import LayerRfc.Resolution
public import LayerDeferred
public import LayerJoin.Effect.ChainArrive
public import LayerJoin.Effect.ChainPull
import all FictionetCore.Groups.layer_Chain_Insts_Fictionet_coreLayerHolds_release
import all FictionetCore.Groups.layer_Chain_Insts_Fictionet_coreLayerLayer_forward_refusal
import all FictionetCore.Groups.layer_Chain_Insts_Fictionet_coreLayerTakes_held
import all FictionetCore.Groups.layer_Chain_Insts_Fictionet_coreLayerTakes_held_refused
import all FictionetCore.Groups.layer_held_through
import all FictionetCore.Groups.layer_teach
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

/-- The records a layer's arrival is stated for: every record, or those
with the boundary evidence the layer declares (`MeetsRfc.arrivalEvidence`). -/
def evidenceOk {Bl : Type} : Option (Bl → Prop) → Bl → Prop
  | none => fun _ => True
  | some evidence => evidence

/-- A statement made for the records with the declared evidence holds of a
record that has it. -/
theorem withArrivalEvidence_apply {Bl : Type} {ev : Option (Bl → Prop)} {b : Bl} {P : Prop}
    (okb : evidenceOk ev b) (h : withArrivalEvidence ev b P) : P := by
  cases ev with
  | none => exact h
  | some E => exact h okb

/-- Every record a layer has handed up, in every state `Inv` relates, is one
`ok` holds of: the lower layer's side of a join whose upper layer states its
arrivals only for records with evidence. -/
def HandsOff {S Bl Ab Rq Ur Rd Rf Q A N : Type}
    (Inv : S → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop) (ok : Ab → Prop) : Prop :=
  ∀ s h x, Inv s h → Ev.up (.record x) ∈ h → ok x

/-- `x` is what an arrival at a layer hands up: its answer, or the record of the unit it then holds. -/
def HandedIn {S Bl Ab Rf Ur Rq Rd N K : Type} (m : layer.Takes S Bl Ab Rf Ur Rq Rd N K) (s : S) (now : U64)
    (b : Bl) (x : Ab) : Prop :=
  ∃ a s', m.arrive s now b = ok (a, s') ∧ (a = .Up x ∨ a = .Held ∧ m.held s' = ok (some x))

theorem withArrivalEvidence_map {S : Type} {ev : Option (S → Prop)} {s : S} {P Q : Prop}
    (imp : P → Q) (before : withArrivalEvidence ev s P) : withArrivalEvidence ev s Q := by
  cases ev with
  | none => exact imp before
  | some _ => exact fun evidence => imp (before evidence)

/-- Every call of `m` and its API returns, and from a state `Inv` relates
to what crossed `h`, it brings the layer to a state `Inv` relates to `h`
grown by what the call passed; a record from below is taken, or left only
with the answer `Done`; a unit the layer holds (`Held`) goes on as
`HeldOn` says; a refusal holds the record refused; a refusal from below of
a unit it wrapped is handed up as its `forward_refusal` makes it; lengths answered are at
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
    (okT : U64 → Prop := fun _ => True) (inside : S → U64 → Prop := fun _ _ => False)
    (arrivalOk : Bl → Prop := fun _ => True)
    (headerEvidence : Option (S → Prop) := none) : Prop where
  arrive : ∀ {s h} (now : U64), okT now → ∀ (b : Bl), arrivalOk b → Inv s h →
    ∃ a s', m.arrive s now b = ok (a, s') ∧ Hands back b a ∧
      ((∃ ls : List (Told Ab A N),
          (a ≠ .Held → Inv s' (h ++ .below b :: answer a ++ ls.map Ev.lost)) ∧
          (a = .Held → HeldOn m backUp Inv s' (h ++ .below b :: answer a ++ ls.map Ev.lost) now)) ∨
        (a = .Done ∧ Inv s' (h ++ [.offered b])))
  pull : ∀ {s h} (now : U64), okT now → Inv s h →
    ∃ p s', m.pull s now = ok (p, s') ∧ Inv s' (h ++ pulled p)
  call : ∀ {s h} (now : U64), okT now → ∀ (q : Q), api.admits s q → Inv s h →
    ∃ x s', api.call s now q = ok (x, s') ∧ Inv s' (h ++ [.above (.call q), .up (.answer x)])
  header : ∀ {s h} (rq : Rq), Inv s h → withArrivalEvidence headerEvidence s (∃ o prepared,
    m.LayerInst.header s rq = ok (o, prepared) ∧ Inv prepared h ∧
    m.LayerInst.header prepared rq = ok (o, prepared) ∧
    (∀ hd, o = .Now hd → hd.len.val ≤ bound ∧ hd.least.val ≤ bound ∧
      (∀ (now : U64), okT now → ∀ (out : Slice U8), hd.len.val ≤ out.length →
        sized rq (out.length - hd.len.val) →
        ∃ s' out', m.LayerInst.wrap prepared now rq out = ok (s', out') ∧ out'.length = out.length ∧
          out'.val.drop hd.len.val = out.val.drop hd.len.val ∧
          sizedDown hd.requested (pad hd.least.val out'.val).length ∧
          Inv s' (h ++ [.above (.unit rq (out.val.drop hd.len.val)),
            .down (.unit hd.requested (pad hd.least.val out'.val))])) ∧
      ∀ (f : N) (selected : Bool), ∃ g, headerRefusal m.LayerInst prepared hd.len selected f = ok g ∧ ∀ (now : U64), okT now →
        Inv prepared (h ++ [.above (.request rq), .down (.request hd.requested), .unsent f,
          .up (.never g)])) ∧
    ∀ f, o = .Never f → ∀ (now : U64), okT now →
      Inv prepared (h ++ [.above (.request rq), .up (.never f)]))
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
    (okT : U64 → Prop := fun _ => True) (arrivalOk : Bl → Prop := fun _ => True) : Prop where
  refused : ∀ {s h s'} (now : U64), okT now → ∀ (b : Bl) (x : Ab) (why : Ur), arrivalOk b →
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
theorem MeetsRfc.lawful {al : Bool} {ev : Option (Bl → Prop)}
    (hm : MeetsRfc m api r rd bound back backUp Rel sized sizedDown al ev) :
    Lawful m api bound back backUp (fun s h => ∃ l, Rel s l h) sized sizedDown
      (fun _ => True) (fun _ _ => False) (evidenceOk ev) where
  arrive := by
    rintro s h now - b okb ⟨l, rel⟩
    obtain ⟨a, s', e, hb, k⟩ := withArrivalEvidence_apply okb (hm.arrive now b rel)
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
    obtain ⟨o, prepared, e, relPrepared, stable, k, -, kn⟩ := hm.header rq rel
    refine ⟨o, prepared, e, ⟨l, relPrepared⟩, stable, fun hd ho => ?_, fun f ho now _ => ?_⟩
    · obtain ⟨bd, bl, k, ku⟩ := k hd ho
      refine ⟨bd, bl, fun now _ out hl hsz => ?_, fun f selected => ?_⟩
      · obtain ⟨s', out', es, ew, l', d', sd', r', -⟩ := k now out hl hsz
        exact ⟨s', out', ew, l', d', sd', _, r'⟩
      · obtain ⟨g, eg, kg⟩ := ku f selected
        refine ⟨g, eg, fun now _ => ?_⟩
        obtain ⟨es, r', -⟩ := kg now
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
theorem MeetsRfc.answers {al : Bool} {ev : Option (Bl → Prop)}
    (hm : MeetsRfc m api r rd bound back backUp Rel sized sizedDown al ev) :
    Answers m backUp (fun s h => ∃ l, Rel s l h) (fun _ => True) (evidenceOk ev) where
  refused := by
    rintro s h s' now - b x why okb ⟨l, rel⟩ ea hb
    obtain ⟨a, s₁, e, -, k⟩ := withArrivalEvidence_apply okb (hm.arrive now b rel)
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
abbrev chainT {Lesson : Type} (up : layer.Takes U Ab Ab' Ur Ur' Rq' Rq N KU) (lo : layer.Takes L Bl Ab Rf Ur Rq Rd N KL)
    (tells : layer.Told L Lesson) (learns : layer.Learns U Lesson) :
    layer.Takes (layer.Chain L U Rq' Rq N) Bl Ab' Rf Ur' Rq' Rd N KU :=
  layer.Chain.Insts.Fictionet_coreLayerTakes up up.LayerInst lo tells learns

/-- A chain translates a refusal from below as its lower layer does, then
as its upper layer does (`Chain::forward_refusal`). -/
theorem chain_forward_refusal {Lesson : Type}
    {up : layer.Takes U Ab Ab' Ur Ur' Rq' Rq N KU}
    {lo : layer.Takes L Bl Ab Rf Ur Rq Rd N KL}
    {tells : layer.Told L Lesson} {learns : layer.Learns U Lesson}
    {s : layer.Chain L U Rq' Rq N} {why g₁ g : N}
    (lower : lo.LayerInst.forward_refusal s.lower why = ok g₁)
    (upper : up.LayerInst.forward_refusal s.upper g₁ = ok g) :
    (chainT up lo tells learns).LayerInst.forward_refusal s why = ok g := by
  simp [chainT,
    layer.Chain.Insts.Fictionet_coreLayerLayer.forward_refusal,
    lower, upper]

/-- A chain's API is its upper layer's: a call goes to the upper layer. -/
def chainApi (api : Api U Q' A') :
    Api (layer.Chain L U Rq' Rq N) Q' A' where
  call s now q := do
    let (x, u) ← api.call s.upper now q
    ok (x, { s with upper := u })
  admits s q := api.admits s.upper q

/-- What two parts linked through a join pass as records: the records the
lower layer handed up are what was offered to the upper layer from below,
and what the lower layer took from above is what the upper layer handed
down, refusals included. Parts joined through a chain between them (not
by one join's calls) are linked this far (`Joined`, `JoinedPair`). -/
structure LinkedRecords (h₁ : List (Ev Bl Ab Rq Ur Rd Rf Q A N))
    (h₂ : List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N)) : Prop where
  up : ups h₁ = (came h₂).map Took.told
  down : aboves h₁ = (downs h₂).map Item.asked

/-- Two parts joined by calls: the records the lower layer handed up are
what was offered to the upper layer from below, taken or not, and what the
lower layer took from above is what the upper layer handed down, refusals
included. -/
structure Linked (h₁ : List (Ev Bl Ab Rq Ur Rd Rf Q A N))
    (h₂ : List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N)) : Prop where
  up : ups h₁ = (came h₂).map Took.told
  down : aboves h₁ = (downs h₂).map Item.asked
  /-- Each IPv6 resolution failure the lower layer handed up is the one the
  upper layer took, in order (`take_failed_v6`, `failed_v6`). -/
  failed : failedUps h₁ = faileds h₂
  /-- Each resolution the upper layer recorded its deferred output waiting on
  is one the lower layer answered (`resolving_v6`, `waiting_for_v6`). The
  lower layer may also answer a resolution to a read that passes through the
  join (`Chain::resolving_v6`) with no upper output waiting on it. -/
  waiting : waitings h₂ ⊆ resolvings h₁

/-- Two parts that passed nothing are joined. -/
theorem Linked.nil : Linked ([] : List (Ev Bl Ab Rq Ur Rd Rf Q A N))
    ([] : List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N)) :=
  ⟨rfl, rfl, rfl, List.nil_subset _⟩

/-- The records two joined parts passed. -/
theorem Linked.records {h₁ : List (Ev Bl Ab Rq Ur Rd Rf Q A N)}
    {h₂ : List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N)} (lk : Linked h₁ h₂) : LinkedRecords h₁ h₂ :=
  ⟨lk.up, lk.down⟩

/-- Every deferral either part of a join logged is in what crossed the
join: the lower part's (`lower`) and the upper part's (`upper`). Every
resolution the join answered across its own side is one a part answered
(`resolving`, `Chain::resolving_v6` reads the lower layer through the upper
layer's header, or asks the upper layer), and every resolution failure the
join handed up its upper part handed up (`failed`, `Chain::take_failed_v6`
asks the upper layer). -/
structure KeepsDeferrals {Bl₁ Ab₁ Rq₁ Ur₁ Rd₁ Rf₁ Q₁ A₁ N₁ Bl₂ Ab₂ Rq₂ Ur₂ Rd₂ Rf₂ Q₂ A₂ N₂
    Bl Ab Rq Ur Rd Rf Q A N : Type}
    (h₁ : List (Ev Bl₁ Ab₁ Rq₁ Ur₁ Rd₁ Rf₁ Q₁ A₁ N₁)) (h₂ : List (Ev Bl₂ Ab₂ Rq₂ Ur₂ Rd₂ Rf₂ Q₂ A₂ N₂))
    (H : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) : Prop where
  lower : deferreds h₁ ⊆ deferreds H
  upper : deferreds h₂ ⊆ deferreds H
  resolving : resolvings H ⊆ resolvings h₁ ++ resolvings h₂
  failed : failedUps H = failedUps h₂

/-- A join that logged nothing keeps what its parts logged, which is nothing. -/
theorem KeepsDeferrals.nil {Bl₁ Ab₁ Rq₁ Ur₁ Rd₁ Rf₁ Q₁ A₁ N₁ Bl₂ Ab₂ Rq₂ Ur₂ Rd₂ Rf₂ Q₂ A₂ N₂
    Bl Ab Rq Ur Rd Rf Q A N : Type} :
    KeepsDeferrals ([] : List (Ev Bl₁ Ab₁ Rq₁ Ur₁ Rd₁ Rf₁ Q₁ A₁ N₁))
      ([] : List (Ev Bl₂ Ab₂ Rq₂ Ur₂ Rd₂ Rf₂ Q₂ A₂ N₂)) ([] : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) :=
  ⟨List.Subset.refl _, List.Subset.refl _, List.nil_subset _, rfl⟩

@[simp] theorem keepsDeferrals_iff {Bl₁ Ab₁ Rq₁ Ur₁ Rd₁ Rf₁ Q₁ A₁ N₁ Bl₂ Ab₂ Rq₂ Ur₂ Rd₂ Rf₂ Q₂ A₂ N₂
    Bl Ab Rq Ur Rd Rf Q A N : Type}
    {h₁ : List (Ev Bl₁ Ab₁ Rq₁ Ur₁ Rd₁ Rf₁ Q₁ A₁ N₁)} {h₂ : List (Ev Bl₂ Ab₂ Rq₂ Ur₂ Rd₂ Rf₂ Q₂ A₂ N₂)}
    {H : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} :
    KeepsDeferrals h₁ h₂ H ↔ deferreds h₁ ⊆ deferreds H ∧ deferreds h₂ ⊆ deferreds H ∧
      resolvings H ⊆ resolvings h₁ ++ resolvings h₂ ∧ failedUps H = failedUps h₂ :=
  ⟨fun k => ⟨k.lower, k.upper, k.resolving, k.failed⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩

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
    (s : layer.Chain L U Rq' Rq N)
    (H : List (Ev Bl Ab' Rq' Ur' Rd Rf Q' A' N)) : Prop :=
  ∃ h₁ h₂, I₁ s.lower h₁ ∧ I₂ s.upper h₂ ∧ Linked h₁ h₂ ∧
    belows H = belows h₁ ∧ came H = came h₁ ∧ downs H = downs h₁ ∧
    outs H = ups h₂ ∧ aboves H = aboves h₂ ∧
    (losts H = [] ∨
      ((∃ t now b t', lo.arrive t now b = ok (.Held, t')) ∧
       (∃ t now b y t', up.arrive t now b = ok (.Up y, t')))) ∧
    KeepsDeferrals h₁ h₂ H

/-- What a chain hands up its upper layer handed up (`outs H = ups h₂`): a
fact of every record the upper layer hands up is one of every record the
chain hands up. -/
theorem ChainInv.handsOff {lo : layer.Takes L Bl Ab Rf Ur Rq Rd N KL}
    {up : layer.Takes U Ab Ab' Ur Ur' Rq' Rq N KU}
    {I₁ : L → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
    {I₂ : U → List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N) → Prop} {ok : Ab' → Prop}
    (hand : HandsOff I₂ ok) : HandsOff (ChainInv lo up I₁ I₂) ok := by
  rintro s H x ⟨h₁, h₂, -, i₂, -, -, -, -, eu, -⟩ mem
  have inOuts : Told.record x ∈ outs H :=
    List.mem_filterMap.mpr ⟨_, mem, rfl⟩
  rw [eu] at inOuts
  obtain ⟨e, he, ee⟩ := List.mem_filterMap.mp inOuts
  cases e <;> simp only [Ev.asUp, Option.some.injEq, reduceCtorEq] at ee
  subst ee
  exact hand _ _ x i₂ he

/-- A chain's `prepare` at `now` defers inside (`prepare_through`): its
lower layer does so in its own `prepare` (`dL`); or, the lower layer having
no output of its own, the upper layer does so in its own (`dU`), or offers
an output for which the lower layer's `header` answers `Later` (the chain
calls the upper layer's `deferred`), or `Never` and the lower layer's
`prepare` after it defers inside. -/
def ChainInside (lo : layer.Takes L Bl Ab Rf Ur Rq Rd N KL)
    (up : layer.Takes U Ab Ab' Ur Ur' Rq' Rq N KU) (dL : L → U64 → Prop) (dU : U → U64 → Prop)
    (s : layer.Chain L U Rq' Rq N) (now : U64) : Prop :=
  dL s.lower now ∨ ∃ l₁, lo.LayerInst.prepare s.lower now = ok (none, l₁) ∧
    (dU s.upper now ∨ ∃ hd u₁, up.LayerInst.prepare s.upper now = ok (some hd, u₁) ∧
      ((∃ l₂, lo.LayerInst.header l₁ hd.requested = ok (.Later, l₂)) ∨
        ∃ f l₂, lo.LayerInst.header l₁ hd.requested = ok (.Never f, l₂) ∧ dL l₂ now))

variable {lo : layer.Takes L Bl Ab Rf Ur Rq Rd N KL} {up : layer.Takes U Ab Ab' Ur Ur' Rq' Rq N KU}
  {api₁ : Api L Q A} {api₂ : Api U Q' A'} {b₁ b₂ : Nat} {back : Rf → Bl → Prop}
  {backM : Ur → Ab → Prop} {backU : Ur' → Ab' → Prop}
  {I₁ : L → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
  {I₂ : U → List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N) → Prop}
  {szU : Rq' → Nat → Prop} {szM : Rq → Nat → Prop} {szD : Rd → Nat → Prop} {okT : U64 → Prop}
  {dL : L → U64 → Prop} {dU : U → U64 → Prop} {okL : Bl → Prop} {okU : Ab → Prop}

variable {Lesson : Type} {tells : layer.Told L Lesson} {learns : layer.Learns U Lesson}

/-- The learner can hand off a lesson while preserving its visible history.
The recipient must account for each admissible lesson in its own invariant. -/
structure Lessons (tells : layer.Told L Lesson) (learns : layer.Learns U Lesson)
    (I₁ : L → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop)
    (I₂ : U → List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N) → Prop)
    (okT : U64 → Prop) (valid : Lesson → Prop) : Prop where
  learned : ∀ {u h}, I₂ u h → ∃ o u', learns.learned u = ok (o,u') ∧
    I₂ u' h ∧ ∀ x, o = some x → valid x
  told : ∀ {l h now x}, okT now → I₁ l h → valid x →
    ∃ l', tells.told l now x = ok l' ∧ I₁ l' h

variable {valid : Lesson → Prop}

theorem Lessons.teach_read (lessons : Lessons tells learns I₁ I₂ okT valid)
    {l u h k now} (hok : okT now) (left : I₁ l h) (right : I₂ u k) :
    ∃ l' u', layer.teach learns tells l u now = ok (l',u') ∧ I₁ l' h ∧ I₂ u' k ∧ (∃ o, learns.learned u = ok (o,u')) := by
  obtain ⟨o,u',learn,j,good⟩ := lessons.learned right
  cases o with
  | none => exact ⟨l,u', by simp [layer.teach, learn], left, j, _, learn⟩
  | some x =>
    obtain ⟨l',tell,i⟩ := lessons.told hok left (good x rfl)
    exact ⟨l',u', by simp [layer.teach, learn, tell], i, j, _, learn⟩

theorem Lessons.teach (lessons : Lessons tells learns I₁ I₂ okT valid)
    {l u h k now} (hok : okT now) (left : I₁ l h) (right : I₂ u k) :
    ∃ l' u', layer.teach learns tells l u now = ok (l',u') ∧ I₁ l' h ∧ I₂ u' k := by
  obtain ⟨l',u',et,il,iu,-⟩ := lessons.teach_read hok left right
  exact ⟨l',u',et,il,iu⟩

/-- A lesson can reach a held lower layer after it computes the refusal
answer but before it releases the unit. That release keeps its history.
Reading the lesson of a holding upper layer must preserve its held unit. -/
structure HeldLessons (lo : layer.Takes L Bl Ab Rf Ur Rq Rd N KL)
    (up : layer.Takes U Ab Ab' Ur Ur' Rq' Rq N KU)
    (tells : layer.Told L Lesson) (learns : layer.Learns U Lesson)
    (I₁ : L → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop)
    (I₂ : U → List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N) → Prop)
    (backM : Ur → Ab → Prop) (backU : Ur' → Ab' → Prop)
    (okT : U64 → Prop) (valid : Lesson → Prop) : Prop
    extends Lessons tells learns I₁ I₂ okT valid where
  release : ∀ {l l' h h' now x k}, okT now → HeldOn lo backM I₁ l h now →
    lo.HoldsInst.release l now k = ok l' → I₁ l' h' → valid x →
    ∃ l₁ l₂, tells.told l now x = ok l₁ ∧ lo.HoldsInst.release l₁ now k = ok l₂ ∧ I₁ l₂ h'
  held : ∀ {u h now}, okT now → HeldOn up backU I₂ u h now →
    ∃ o u', learns.learned u = ok (o,u') ∧ HeldOn up backU I₂ u' h now ∧
      ∀ x, o = some x → valid x

theorem HeldLessons.teach_release
    (lessons : HeldLessons lo up tells learns I₁ I₂ backM backU okT valid)
    {l u l' h h' z now k} (hok : okT now) (held : HeldOn lo backM I₁ l h now)
    (release : lo.HoldsInst.release l now k = ok l') (left : I₁ l' h') (right : I₂ u z) :
    ∃ l₁ l₂ u', layer.teach learns tells l u now = ok (l₁,u') ∧
      lo.HoldsInst.release l₁ now k = ok l₂ ∧ I₁ l₂ h' ∧ I₂ u' z := by
  obtain ⟨o,u',learn,j,good⟩ := lessons.learned right
  cases o with
  | none => exact ⟨l,l',u', by simp [layer.teach, learn],release,left,j⟩
  | some x =>
    obtain ⟨l₁,l₂,tell,release',i⟩ := lessons.release hok held release left (good x rfl)
    exact ⟨l₁,l₂,u', by simp [layer.teach, learn, tell],release',i,j⟩

theorem HeldLessons.teach_held
    (lessons : HeldLessons lo up tells learns I₁ I₂ backM backU okT valid)
    {l u h z now} (hok : okT now) (left : I₁ l h) (held : HeldOn up backU I₂ u z now) :
    ∃ l' u', layer.teach learns tells l u now = ok (l',u') ∧ I₁ l' h ∧ HeldOn up backU I₂ u' z now := by
  obtain ⟨o,u',learn,j,good⟩ := lessons.held hok held
  cases o with
  | none => exact ⟨l,u', by simp [layer.teach, learn],left,j⟩
  | some x =>
    obtain ⟨l',tell,i⟩ := lessons.told hok left (good x rfl)
    exact ⟨l',u', by simp [layer.teach, learn, tell],i,j⟩

/-- What a join asks of its two parts for an IPv6 address resolution, each
recorded as the event it is (RFC 4861 section 7.2.2):
* `takeFailed`: the lower layer hands up the resolution failures it owes
  (`take_failed_v6`), each recorded as handed up (`Ev.failedUp`);
* `failed`: the upper layer takes one the lower layer handed up, from a
  state its invariant holds of (`take_failed_v6` returned that token), by
  `failed_v6`, recorded as taken from below (`Ev.failed`);
* `resolving`: the lower layer answers the resolution a unit waits on
  (`resolving_v6`), recorded as answered (`Ev.resolving`);
* `waiting`: for the resolution the lower layer answered, from a state its
  invariant holds of, for the request the upper layer's output names
  (`hd.requested`), the upper layer, whose `prepare` from a related state
  `u₀` offered the output (`u`, related to `k`), records the output it defers
  as waiting on it (`waiting_for_v6`), recorded as taken from below
  (`Ev.waiting`), and then defers it as it would have without. The
  `prepare` it came from tells a pair which of its layers offered it, the one
  whose turn it is.
The token is the link's resolution serial, recorded as its value. -/
structure JoinResolution (lo : layer.Takes L Bl Ab Rf Ur Rq Rd N KL)
    (up : layer.Takes U Ab Ab' Ur Ur' Rq' Rq N KU)
    (I₁ : L → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop)
    (I₂ : U → List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N) → Prop)
    (okT : U64 → Prop) : Prop where
  takeFailed : ∀ {l h}, I₁ l h → ∃ o l',
    lo.LayerInst.take_failed_v6 l = ok (o, l') ∧
      I₁ l' (h ++ o.toList.map fun t => Ev.failedUp t.val)
  failed : ∀ {l l' h u k now} (t : U64), I₁ l h →
    lo.LayerInst.take_failed_v6 l = ok (some t, l') → okT now → I₂ u k → ∃ u',
    up.LayerInst.failed_v6 u now t = ok u' ∧ I₂ u' (k ++ [Ev.failed t.val])
  resolving : ∀ {l h} (q : Rq), I₁ l h → ∃ o l',
    lo.LayerInst.resolving_v6 l q = ok (o, l') ∧
      I₁ l' (h ++ o.toList.map fun t => Ev.resolving t.val)
  waiting : ∀ {l l' h u u' k now u₀ k₀ hd} (t : U64), I₁ l h →
    lo.LayerInst.resolving_v6 l hd.requested = ok (some t, l') → okT now →
    up.LayerInst.deferred u now = ok u' →
    I₂ u' (k ++ [Ev.deferred (callTime now)]) →
    I₂ u₀ k₀ → up.LayerInst.prepare u₀ now = ok (some hd, u) → I₂ u k → ∃ w d,
      up.LayerInst.waiting_for_v6 u t = ok w ∧ up.LayerInst.deferred w now = ok d ∧
      I₂ d (k ++ [Ev.waiting t.val, Ev.deferred (callTime now)])

/-- Layers that keep the defaults of `base/core/src/layer.rs` for the four
calls (the lower layer owes no failure and answers no resolution, the upper
layer's `failed_v6` does nothing) meet `JoinResolution` when the upper
layer's invariant admits the failure it ignores. With no resolution
answered, no output waits on one. -/
theorem JoinResolution.defaults
    (noFailure : ∀ l, lo.LayerInst.take_failed_v6 l = ok (none, l))
    (noResolution : ∀ l q, lo.LayerInst.resolving_v6 l q = ok (none, l))
    (failedNoOp : ∀ u now t, up.LayerInst.failed_v6 u now t = ok u)
    (failedKept : ∀ {u k} (t : Nat), I₂ u k → I₂ u (k ++ [Ev.failed t])) :
    JoinResolution lo up I₁ I₂ okT where
  takeFailed := fun {l h} i => ⟨none, l, noFailure l, by simpa using i⟩
  failed := fun {_ _ _ u k now} t _ _ _ i => ⟨u, failedNoOp u now t, failedKept _ i⟩
  resolving := fun {l h} q i => ⟨none, l, noResolution l q, by simpa using i⟩
  waiting := fun {l l' h u u' k now _ _ hd} t _ e _ _ _ _ _ _ => by
    rw [noResolution l hd.requested] at e
    simp at e

/-- A unit the upper layer of a chain holds is the chain's: `Chain`'s
`held`, `held_refused` and `release` are the upper layer's. -/
theorem chain_heldOn {s : layer.Chain L U Rq' Rq N}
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
    HeldOn (chainT up lo tells learns) backU (ChainInv lo up I₁ I₂) s H now where
  drop := by
    obtain ⟨u', er, j₂⟩ := k₂.drop
    refine ⟨{ s with upper := u' }, by
      simp [layer.Chain.Insts.Fictionet_coreLayerHolds.release, er], _, _, i₁, j₂, ⟨?_, ?_, ?_, ?_⟩,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp [dk.lower, dk.upper, dk.resolving, dk.failed, lk.up, lk.down, lk.failed, lk.waiting, eb, ev, ed, eu, ea, eh]
  held := by
    obtain ⟨o, eo, ko⟩ := k₂.held
    refine ⟨o, by simp [layer.Chain.Insts.Fictionet_coreLayerTakes.held, eo], fun x hx => ?_⟩
    obtain ⟨⟨u', er, j₂⟩, kr⟩ := ko x hx
    refine ⟨⟨{ s with upper := u' }, by
      simp [layer.Chain.Insts.Fictionet_coreLayerHolds.release, er], _, _, i₁, j₂,
      ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun why hw => ?_⟩
    rotate_left 14
    · obtain ⟨k, ek, u'', er', j₂'⟩ := kr why hw
      refine ⟨k, by simp [layer.Chain.Insts.Fictionet_coreLayerTakes.held_refused, ek],
        { s with upper := u'' }, by simp [layer.Chain.Insts.Fictionet_coreLayerHolds.release, er'],
        _, _, i₁, j₂', ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals simp [dk.lower, dk.upper, dk.resolving, dk.failed, lk.up, lk.down, lk.failed, lk.waiting, eb, ev, ed, eu, ea, eh]
    all_goals simp [dk.lower, dk.upper, dk.resolving, dk.failed, lk.up, lk.down, lk.failed, lk.waiting, eb, ev, ed, eu, ea, eh]

/-- The unit the lower layer of a chain holds, handed to the upper layer by
`held_through`: the chain's invariant holds after it, with the arrival taken
and every record the upper layer handed up from that unit let go (`lost`). `hand` is asked of that unit
alone. -/
theorem chain_held {headerUp : Option (U → Prop)} (lessons : HeldLessons lo up tells learns I₁ I₂ backM backU okT valid)
    (hu : Lawful up api₂ b₂ backM backU I₂ szU szM okT dU okU headerUp) 
    {s : layer.Chain L U Rq' Rq N}
    {H : List (Ev Bl Ab' Rq' Ur' Rd Rf Q' A' N)} {h₁ : List (Ev Bl Ab Rq Ur Rd Rf Q A N)}
    {h₂ : List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N)} {s₁ : L} (now : U64) (hok : okT now) (b : Bl)
    (i₂ : I₂ s.upper h₂) (lk : Linked h₁ h₂)
    (eb : belows H = belows h₁) (ev : came H = came h₁) (ed : downs H = downs h₁)
    (eu : outs H = ups h₂) (ea : aboves H = aboves h₂)
    (eh : losts H = [] ∨
      ((∃ t now b t', lo.arrive t now b = ok (.Held, t')) ∧
       (∃ t now b y t', up.arrive t now b = ok (.Up y, t'))))
    (dk : KeepsDeferrals h₁ h₂ H)
    (hand : ∀ {x l h}, lo.held s₁ = ok (some x) → I₁ l h → Ev.up (.record x) ∈ h → okU x)
    (ls₁ : List (Told Ab A N)) (canHold : ∃ t now b t', lo.arrive t now b = ok (.Held, t'))
    (k₁ : HeldOn lo backM I₁ s₁ (h₁ ++ .below b :: answer .Held ++ ls₁.map Ev.lost) now) :
    ∃ l' u', layer.held_through lo tells up learns s₁ s.upper now = ok (l', u') ∧
      ∃ ls : List (Told Ab' A' N),
        (ls ≠ [] → ∃ x y u', lo.held s₁ = ok (some x) ∧ up.arrive s.upper now x = ok (.Up y, u')) ∧
        ChainInv lo up I₁ I₂ ({ s with lower := l', upper := u' } : layer.Chain L U Rq' Rq N)
          (H ++ [.below b] ++ ls.map Ev.lost) := by
  obtain ⟨o, eo, ko⟩ := k₁.held
  cases o with
  | none =>
    obtain ⟨s₁', er, j₁⟩ := k₁.drop
    obtain ⟨_,l',u',et,rel,il,iu⟩ := lessons.teach_release hok k₁ er j₁ (i₂)
    refine ⟨l', u', ?_, [], nofun, _, h₂, il, iu, ⟨?_, ?_, ?_, ?_⟩,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [layer.held_through, et, rel, eo, er]
    all_goals simp [dk.lower, dk.upper, dk.resolving, dk.failed, answer, lk.up, lk.down, lk.failed, lk.waiting, eb, ev, ed, eu, ea, eh]
  | some x =>
    obtain ⟨⟨s₁', er, j₁⟩, kr⟩ := ko x rfl
    obtain ⟨a₂, s₂, e₂, hb₂, j₂⟩ := hu.arrive now hok x (hand eo j₁ (by simp)) i₂
    rcases j₂ with ⟨ls₂, j₂, hk₂⟩ | ⟨rfl, j₂⟩
    · cases a₂ with
      | Done =>
        obtain ⟨_,l',u',et,rel,il,iu⟩ := lessons.teach_release hok k₁ er j₁ (j₂ (by intro c; cases c))
        refine ⟨l', u', ?_, [], nofun, _, _, il, iu, ⟨?_, ?_, ?_, ?_⟩,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [layer.held_through, et, rel, eo, e₂, er]
        all_goals simp [dk.lower, dk.upper, dk.resolving, dk.failed, answer, lk.up, lk.down, lk.failed, lk.waiting, eb, ev, ed, eu, ea, eh]
      | Up y =>
        have canUp : ∃ t now b y t', up.arrive t now b = ok (.Up y, t') :=
          ⟨s.upper, now, x, y, s₂, e₂⟩
        obtain ⟨_,l',u',et,rel,il,iu⟩ := lessons.teach_release hok k₁ er j₁ (j₂ (by intro c; cases c))
        refine ⟨l', u', ?_, [Told.record y], fun _ => ⟨x, y, s₂, eo, e₂⟩, _, _, il, iu,
          ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [layer.held_through, et, rel, eo, e₂, er]
        all_goals simp [dk.lower, dk.upper, dk.resolving, dk.failed, answer, lk.up, lk.down, lk.failed, lk.waiting, eb, ev, ed, eu, ea, canHold, canUp]
      | Held =>
        obtain ⟨s₂', er₂, j₂'⟩ := (hk₂ rfl).drop
        obtain ⟨_,l',u',et,rel,il,iu⟩ := lessons.teach_release hok k₁ er j₁ (j₂')
        refine ⟨l', u', ?_, [], nofun, _, _, il, iu, ⟨?_, ?_, ?_, ?_⟩,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [layer.held_through, et, rel, eo, e₂, er₂, er]
        all_goals simp [dk.lower, dk.upper, dk.resolving, dk.failed, answer, lk.up, lk.down, lk.failed, lk.waiting, eb, ev, ed, eu, ea, eh]
      | Refused why =>
        obtain ⟨kk, ek, s₁'', er', j₁'⟩ := kr why hb₂
        obtain ⟨_,l',u',et,rel,il,iu⟩ := lessons.teach_release hok k₁ er' j₁' (j₂ (by intro c; cases c))
        refine ⟨l', u', ?_, [], nofun, _, _, il, iu, ⟨?_, ?_, ?_, ?_⟩,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [layer.held_through, et, rel, eo, e₂, ek, er']
        all_goals simp [dk.lower, dk.upper, dk.resolving, dk.failed, answer, Item.asked, lk.up, lk.down, lk.failed, lk.waiting, eb, ev, ed, eu, ea, eh]
    · obtain ⟨_,l',u',et,rel,il,iu⟩ := lessons.teach_release hok k₁ er j₁ (j₂)
      refine ⟨l', u', ?_, [], nofun, _, _, il, iu, ⟨?_, ?_, ?_, ?_⟩,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [layer.held_through, et, rel, eo, e₂, er]
      all_goals simp [dk.lower, dk.upper, dk.resolving, dk.failed, answer, lk.up, lk.down, lk.failed, lk.waiting, eb, ev, ed, eu, ea, eh]

/-- An arrival at a chain. `hand` is asked of the records this arrival hands to the upper layer, and what the
chain hands up or lets go is the upper layer's answer to one of them. -/
theorem chain_arrive_handed {headerLo : Option (L → Prop)} {headerUp : Option (U → Prop)} (lessons : HeldLessons lo up tells learns I₁ I₂ backM backU okT valid)
    (hl : Lawful lo api₁ b₁ back backM I₁ szM szD okT dL okL headerLo) (ha : Answers lo backM I₁ okT okL)
    (hu : Lawful up api₂ b₂ backM backU I₂ szU szM okT dU okU headerUp)
    {s : layer.Chain L U Rq' Rq N}
    {H : List (Ev Bl Ab' Rq' Ur' Rd Rf Q' A' N)} (now : U64) (hok : okT now) (b : Bl) (okb : okL b)
    (hand : ∀ {x l h}, HandedIn lo s.lower now b x → I₁ l h → Ev.up (.record x) ∈ h → okU x)
    (inv : ChainInv lo up I₁ I₂ s H) :
    ∃ a s', (chainT up lo tells learns).arrive s now b = ok (a, s') ∧ Hands back b a ∧
      ((∃ ls : List (Told Ab' A' N),
          ((∃ y, a = .Up y) ∨ ls ≠ [] → ∃ x y u', HandedIn lo s.lower now b x ∧ up.arrive s.upper now x = ok (.Up y, u')) ∧
          (a ≠ .Held → ChainInv lo up I₁ I₂ s' (H ++ .below b :: answer a ++ ls.map Ev.lost)) ∧
          (a = .Held → HeldOn (chainT up lo tells learns) backU (ChainInv lo up I₁ I₂) s'
            (H ++ .below b :: answer a ++ ls.map Ev.lost) now)) ∨
        (a = .Done ∧ ChainInv lo up I₁ I₂ s' (H ++ [.offered b]))) := by
  obtain ⟨h₁, h₂, i₁, i₂, lk, eb, ev, ed, eu, ea, eh, dk⟩ := inv
  obtain ⟨a₁, s₁, e₁, hb₁, j₁⟩ := hl.arrive now hok b okb i₁
  rcases j₁ with ⟨ls₁, j₁, hk₁⟩ | ⟨rfl, j₁⟩
  · cases a₁ with
    | Done =>
      obtain ⟨u', eu', i₂'⟩ := hu.unblocked i₂
      refine ⟨.Done, { s with lower := s₁, upper := u' }, ?_, trivial, Or.inl ⟨[], by simp, fun _ => ⟨_, h₂, j₁ (by intro c; cases c), i₂',
        ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun h => by cases h⟩⟩
      · exact chain_arrive_effect.2 (.done e₁ eu')
      all_goals simp [dk.lower, dk.upper, dk.resolving, dk.failed, answer, lk.up, lk.down, lk.failed, lk.waiting, eb, ev, ed, eu, ea, eh]
    | Refused f =>
      refine ⟨.Refused f, { s with lower := s₁ }, ?_, hb₁, Or.inl ⟨[], by simp, fun _ => ⟨_, h₂, j₁ (by intro c; cases c), i₂,
        ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun h => by cases h⟩⟩
      · exact chain_arrive_effect.2 (.refused e₁)
      all_goals simp [dk.lower, dk.upper, dk.resolving, dk.failed, answer, lk.up, lk.down, lk.failed, lk.waiting, eb, ev, ed, eu, ea, eh]
    | Held =>
      obtain ⟨l', u', eht, ls, told, inv'⟩ := chain_held lessons hu now hok b i₂ lk eb ev ed eu ea eh dk
        (fun held => hand ⟨_, _, e₁, .inr ⟨rfl, held⟩⟩) ls₁ ⟨_, _, _, _, e₁⟩ (hk₁ rfl)
      refine ⟨.Done, { s with lower := l', upper := u' }, ?_, trivial,
        Or.inl ⟨ls, fun up => have ⟨x, y, u, held, arrived⟩ := told (by simpa using up)
          ⟨x, y, u, ⟨_, _, e₁, .inr ⟨rfl, held⟩⟩, arrived⟩, fun _ => by simpa [answer] using inv', fun h => by cases h⟩⟩
      exact chain_arrive_effect.2 (.held e₁ eht)
    | Up x =>
      have j₁ := j₁ (by intro c; cases c)
      obtain ⟨a₂, s₂, e₂, hb₂, j₂⟩ := hu.arrive now hok x (hand ⟨_, _, e₁, .inl rfl⟩ j₁ (by simp [answer])) i₂
      rcases j₂ with ⟨ls₂, j₂, hk₂⟩ | ⟨rfl, j₂⟩
      · cases a₂ with
        | Done =>
          obtain ⟨l',u',et,il,iu⟩ := lessons.toLessons.teach hok j₁ (j₂ (by intro c; cases c))
          refine ⟨.Done, { s with lower := l', upper := u' }, ?_, trivial, Or.inl ⟨[], by simp, fun _ => ⟨_, _, il, iu, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun h => by cases h⟩⟩
          · exact chain_arrive_effect.2 (.up e₁ e₂ rfl et)
          all_goals simp [dk.lower, dk.upper, dk.resolving, dk.failed, answer, lk.up, lk.down, lk.failed, lk.waiting, eb, ev, ed, eu, ea, eh]
        | Refused why =>
          obtain ⟨s₃, e₃, j₃⟩ := ha.refused now hok b x why okb i₁ e₁ hb₂
          obtain ⟨l',u',et,il,iu⟩ := lessons.toLessons.teach hok j₃ (j₂ (by intro c; cases c))
          refine ⟨.Done, { s with lower := l', upper := u' }, ?_, trivial, Or.inl ⟨[], by simp, fun _ => ⟨_, _, il, iu, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun h => by cases h⟩⟩
          · exact chain_arrive_effect.2 (.up e₁ e₂ e₃ et)
          all_goals simp [dk.lower, dk.upper, dk.resolving, dk.failed, answer, Item.asked, lk.up, lk.down, lk.failed, lk.waiting, eb, ev, ed, eu, ea, eh]
        | Up y =>
          obtain ⟨l',u',et,il,iu⟩ := lessons.toLessons.teach hok j₁ (j₂ (by intro c; cases c))
          refine ⟨.Up y, { s with lower := l', upper := u' }, ?_, trivial, Or.inl ⟨[], fun _ => ⟨x, y, s₂, ⟨_, _, e₁, .inl rfl⟩, e₂⟩, fun _ => ⟨_, _, il, iu, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun h => by cases h⟩⟩
          · exact chain_arrive_effect.2 (.up e₁ e₂ rfl et)
          all_goals simp [dk.lower, dk.upper, dk.resolving, dk.failed, answer, lk.up, lk.down, lk.failed, lk.waiting, eb, ev, ed, eu, ea, eh]
        | Held =>
          obtain ⟨l',u',et,il,iu⟩ := lessons.teach_held hok j₁ (hk₂ rfl)
          have hon := chain_heldOn (tells := tells) (learns := learns) (lo := lo) (up := up) (I₁ := I₁) (I₂ := I₂) (backU := backU)
            (s := { s with lower := l', upper := u' }) (H := H ++ [.below b]) il
            ⟨by simp [answer, lk.up], by simp [answer, lk.down], by simp [answer, lk.failed], by simp [answer, lk.waiting]⟩ (by simp [answer, eb])
            (by simp [answer, ev]) (by simp [answer, ed]) (by simp [answer, eu])
            (by simp [answer, ea]) (by simp [answer, eh]) ⟨by simp [answer, dk.lower],
            by simp [answer, dk.upper], by simp [answer, dk.resolving], by simp [answer, dk.failed]⟩ iu
          refine ⟨.Held, { s with lower := l', upper := u' }, ?_, trivial,
            Or.inl ⟨[], by simp, fun h => absurd rfl h, fun _ => by simpa [answer] using hon⟩⟩
          exact chain_arrive_effect.2 (.up e₁ e₂ rfl et)
      · obtain ⟨l',u',et,il,iu⟩ := lessons.toLessons.teach hok j₁ (j₂)
        refine ⟨.Done, { s with lower := l', upper := u' }, ?_, trivial, Or.inl ⟨[], by simp, fun _ => ⟨_, _, il, iu,
          ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun h => by cases h⟩⟩
        · exact chain_arrive_effect.2 (.up e₁ e₂ rfl et)
        all_goals simp [dk.lower, dk.upper, dk.resolving, dk.failed, answer, lk.up, lk.down, lk.failed, lk.waiting, eb, ev, ed, eu, ea, eh]
  · obtain ⟨u', eu', i₂'⟩ := hu.unblocked i₂
    refine ⟨.Done, { s with lower := s₁, upper := u' }, ?_, trivial, Or.inr ⟨rfl, _, h₂, j₁, i₂',
      ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · exact chain_arrive_effect.2 (.done e₁ eu')
    all_goals simp [dk.lower, dk.upper, dk.resolving, dk.failed, lk.up, lk.down, lk.failed, lk.waiting, eb, ev, ed, eu, ea, eh]

theorem chain_arrive {headerLo : Option (L → Prop)} {headerUp : Option (U → Prop)} (lessons : HeldLessons lo up tells learns I₁ I₂ backM backU okT valid)
    (hl : Lawful lo api₁ b₁ back backM I₁ szM szD okT dL okL headerLo) (ha : Answers lo backM I₁ okT okL)
    (hu : Lawful up api₂ b₂ backM backU I₂ szU szM okT dU okU headerUp) (hand : HandsOff I₁ okU)
    {s : layer.Chain L U Rq' Rq N}
    {H : List (Ev Bl Ab' Rq' Ur' Rd Rf Q' A' N)} (now : U64) (hok : okT now) (b : Bl) (okb : okL b)
    (inv : ChainInv lo up I₁ I₂ s H) :
    ∃ a s', (chainT up lo tells learns).arrive s now b = ok (a, s') ∧ Hands back b a ∧
      ((∃ ls : List (Told Ab' A' N),
          (a ≠ .Held → ChainInv lo up I₁ I₂ s' (H ++ .below b :: answer a ++ ls.map Ev.lost)) ∧
          (a = .Held → HeldOn (chainT up lo tells learns) backU (ChainInv lo up I₁ I₂) s'
            (H ++ .below b :: answer a ++ ls.map Ev.lost) now)) ∨
        (a = .Done ∧ ChainInv lo up I₁ I₂ s' (H ++ [.offered b]))) := by
  obtain ⟨a, s', ran, hands, ⟨ls, -, kept⟩ | offered⟩ := chain_arrive_handed lessons hl ha hu now hok b okb
    (fun _ rel here => hand _ _ _ rel here) inv
  · exact ⟨a, s', ran, hands, .inl ⟨ls, kept⟩⟩
  · exact ⟨a, s', ran, hands, .inr offered⟩

/-- One step of what a chain owes up: a record its lower layer owes goes to
the upper layer, which takes it, refuses it (the lower layer answers),
holds it (and lets it go) or hands up its own record; when the lower layer
owes none, the upper layer's own. `hand` is asked of the record the lower layer's own pull hands up. -/
theorem chain_pull_handed {headerLo : Option (L → Prop)} {headerUp : Option (U → Prop)} (lessons : Lessons tells learns I₁ I₂ okT valid)
    (res : JoinResolution lo up I₁ I₂ okT)
    (hl : Lawful lo api₁ b₁ back backM I₁ szM szD okT dL okL headerLo) (ha : Answers lo backM I₁ okT okL)
    (hu : Lawful up api₂ b₂ backM backU I₂ szU szM okT dU okU headerUp)
    {s : layer.Chain L U Rq' Rq N}
    {H : List (Ev Bl Ab' Rq' Ur' Rd Rf Q' A' N)} (now : U64) (hok : okT now)
    (hand : ∀ {x l h}, (∃ l', lo.pull s.lower now = ok (.Up x, l')) → I₁ l h → Ev.up (.record x) ∈ h → okU x)
    (inv : ChainInv lo up I₁ I₂ s H) :
    ∃ p s', (chainT up lo tells learns).pull s now = ok (p, s') ∧ ChainInv lo up I₁ I₂ s' (H ++ pulled p) := by
  obtain ⟨h₁, h₂, i₁, i₂, lk, eb, ev, ed, eu, ea, eh, dk⟩ := inv
  obtain ⟨p₁, s₁, e₁, j₁⟩ := hl.pull now hok i₁
  cases p₁ with
  | Nothing =>
    obtain ⟨p₂, s₂, e₂, j₂⟩ := hu.pull now hok i₂
    refine ⟨p₂, { s with lower := s₁, upper := s₂ }, ?_, _, _, j₁, j₂,
      ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact chain_pull_effect.2 (.upper e₁ e₂)
    all_goals cases p₂ <;> simp [dk.lower, dk.upper, dk.resolving, dk.failed, pulled, lk.up, lk.down, lk.failed, lk.waiting, eb, ev, ed, eu, ea, eh]
  | Taken =>
    -- A resolution failure the lower layer owes is taken by the upper layer,
    -- each recorded on its side; then the upper layer is told it may send.
    obtain ⟨notice, l', read, il⟩ := res.takeFailed j₁
    cases notice with
    | none =>
      obtain ⟨u', unblocked, i₂'⟩ := hu.unblocked i₂
      refine ⟨.Taken, { s with lower := l', upper := u' }, ?_, _, h₂, il, i₂',
        ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact chain_pull_effect.2 (.step e₁ read rfl unblocked)
      all_goals simp [dk.lower, dk.upper, dk.resolving, dk.failed, pulled, lk.up, lk.down, lk.failed,
        lk.waiting, eb, ev, ed, eu, ea, eh]
    | some t =>
      obtain ⟨u₁, report, iu⟩ := res.failed t j₁ read hok i₂
      obtain ⟨u', unblocked, i₂'⟩ := hu.unblocked iu
      refine ⟨.Taken, { s with lower := l', upper := u' }, ?_, _, _, il, i₂',
        ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact chain_pull_effect.2 (.step e₁ read report unblocked)
      all_goals simp [dk.lower, dk.upper, dk.resolving, dk.failed, pulled, lk.up, lk.down, lk.failed,
        lk.waiting, eb, ev, ed, eu, ea, eh]
  | Up x =>
    obtain ⟨a₂, s₂, e₂, hb₂, j₂⟩ := hu.arrive now hok x (hand ⟨_, e₁⟩ j₁ (by simp [pulled])) i₂
    rcases j₂ with ⟨ls₂, j₂, hk₂⟩ | ⟨rfl, j₂⟩
    · cases a₂ with
      | Done =>
        obtain ⟨l',u',et,il,iu⟩ := lessons.teach hok j₁ (j₂ (by intro c; cases c))
        refine ⟨.Taken, { s with lower := l', upper := u' }, ?_, _, _, il, iu,
          ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · exact chain_pull_effect.2 (.up e₁ e₂ ⟨rfl, rfl⟩ et)
        all_goals simp [dk.lower, dk.upper, dk.resolving, dk.failed, pulled, answer, lk.up, lk.down, lk.failed, lk.waiting, eb, ev, ed, eu, ea, eh]
      | Refused why =>
        obtain ⟨s₃, e₃, j₃⟩ := ha.pulled now hok x why i₁ e₁ hb₂
        obtain ⟨l',u',et,il,iu⟩ := lessons.teach hok j₃ (j₂ (by intro c; cases c))
        refine ⟨.Taken, { s with lower := l', upper := u' }, ?_, _, _, il, iu,
          ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · exact chain_pull_effect.2 (.up e₁ e₂ ⟨e₃, rfl⟩ et)
        all_goals simp [dk.lower, dk.upper, dk.resolving, dk.failed, pulled, answer, Item.asked, lk.up, lk.down, lk.failed, lk.waiting, eb, ev, ed, eu, ea, eh]
      | Held =>
        obtain ⟨s₂', er₂, j₂'⟩ := (hk₂ rfl).drop
        obtain ⟨l',u',et,il,iu⟩ := lessons.teach hok j₁ (j₂')
        refine ⟨.Taken, { s with lower := l', upper := u' }, ?_, _, _, il, iu,
          ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · exact chain_pull_effect.2 (.up e₁ e₂ ⟨rfl, er₂⟩ et)
        all_goals simp [dk.lower, dk.upper, dk.resolving, dk.failed, pulled, answer, lk.up, lk.down, lk.failed, lk.waiting, eb, ev, ed, eu, ea, eh]
      | Up y =>
        obtain ⟨l',u',et,il,iu⟩ := lessons.teach hok j₁ (j₂ (by intro c; cases c))
        refine ⟨.Up y, { s with lower := l', upper := u' }, ?_, _, _, il, iu,
          ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · exact chain_pull_effect.2 (.up e₁ e₂ ⟨rfl, rfl⟩ et)
        all_goals simp [dk.lower, dk.upper, dk.resolving, dk.failed, pulled, answer, lk.up, lk.down, lk.failed, lk.waiting, eb, ev, ed, eu, ea, eh]
    · obtain ⟨l',u',et,il,iu⟩ := lessons.teach hok j₁ (j₂)
      refine ⟨.Taken, { s with lower := l', upper := u' }, ?_, _, _, il, iu,
        ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact chain_pull_effect.2 (.up e₁ e₂ ⟨rfl, rfl⟩ et)
      all_goals simp [dk.lower, dk.upper, dk.resolving, dk.failed, pulled, lk.up, lk.down, lk.failed, lk.waiting, eb, ev, ed, eu, ea, eh]

theorem chain_pull {headerLo : Option (L → Prop)} {headerUp : Option (U → Prop)} (lessons : Lessons tells learns I₁ I₂ okT valid)
    (res : JoinResolution lo up I₁ I₂ okT)
    (hl : Lawful lo api₁ b₁ back backM I₁ szM szD okT dL okL headerLo) (ha : Answers lo backM I₁ okT okL)
    (hu : Lawful up api₂ b₂ backM backU I₂ szU szM okT dU okU headerUp) (hand : HandsOff I₁ okU)
    {s : layer.Chain L U Rq' Rq N}
    {H : List (Ev Bl Ab' Rq' Ur' Rd Rf Q' A' N)} (now : U64) (hok : okT now)
    (inv : ChainInv lo up I₁ I₂ s H) :
    ∃ p s', (chainT up lo tells learns).pull s now = ok (p, s') ∧ ChainInv lo up I₁ I₂ s' (H ++ pulled p) :=
  chain_pull_handed lessons res hl ha hu now hok (fun _ rel here => hand _ _ _ rel here) inv

theorem chain_call {headerUp : Option (U → Prop)} (hu : Lawful up api₂ b₂ backM backU I₂ szU szM okT dU okU headerUp)
    {s : layer.Chain L U Rq' Rq N}
    {H : List (Ev Bl Ab' Rq' Ur' Rd Rf Q' A' N)} (now : U64) (hok : okT now) (q : Q')
    (ha : api₂.admits s.upper q) (inv : ChainInv lo up I₁ I₂ s H) :
    ∃ x s', (chainApi (L := L) api₂).call s now q = ok (x, s') ∧
      ChainInv lo up I₁ I₂ s' (H ++ [.above (.call q), .up (.answer x)]) := by
  obtain ⟨h₁, h₂, i₁, i₂, lk, eb, ev, ed, eu, ea, eh, dk⟩ := inv
  obtain ⟨x, s₂, e₂, j₂⟩ := hu.call now hok q ha i₂
  refine ⟨x, { s with upper := s₂ }, ?_, h₁, _, i₁, j₂, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [chainApi, e₂]
  all_goals simp [dk.lower, dk.upper, dk.resolving, dk.failed, lk.up, lk.down, lk.failed, lk.waiting, eb, ev, ed, eu, ea, eh, eh]

/-- What a chain's `header` answers keeps the chain's invariant, as the
form asks of one layer's: `Now`, with `wrap` and with the SEND's error
passed on; `Never`, with the SEND's error handed up. -/
abbrev ChainHeader (tells : layer.Told L Lesson) (learns : layer.Learns U Lesson) (lo : layer.Takes L Bl Ab Rf Ur Rq Rd N KL)
    (up : layer.Takes U Ab Ab' Ur Ur' Rq' Rq N KU) (b₁ b₂ : Nat)
    (I₁ : L → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop)
    (I₂ : U → List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N) → Prop)
    (szU : Rq' → Nat → Prop) (szD : Rd → Nat → Prop) (okT : U64 → Prop)
    (s : layer.Chain L U Rq' Rq N)
    (H : List (Ev Bl Ab' Rq' Ur' Rd Rf Q' A' N)) (rq : Rq') (o : layer.Sending Rd N) : Prop :=
  (∀ hd, o = .Now hd → hd.len.val ≤ b₁ + b₂ ∧ hd.least.val ≤ b₁ + b₂ ∧
    (∀ (now : U64), okT now → ∀ (out : Slice U8), hd.len.val ≤ out.length →
      szU rq (out.length - hd.len.val) →
      ∃ s' out', (chainT up lo tells learns).LayerInst.wrap s now rq out = ok (s', out') ∧
        out'.length = out.length ∧
        out'.val.drop hd.len.val = out.val.drop hd.len.val ∧
        szD hd.requested (pad hd.least.val out'.val).length ∧
        ChainInv lo up I₁ I₂ s' (H ++ [.above (.unit rq (out.val.drop hd.len.val)),
          .down (.unit hd.requested (pad hd.least.val out'.val))])) ∧
    ∀ (f : N) (selected : Bool), ∃ g,
      headerRefusal (chainT up lo tells learns).LayerInst s hd.len selected f = ok g ∧
      ∀ (now : U64), okT now → ChainInv lo up I₁ I₂ s (H ++ [.above (.request rq),
        .down (.request hd.requested), .unsent f, .up (.never g)])) ∧
  ∀ f, o = .Never f → ∀ (now : U64), okT now →
    ChainInv lo up I₁ I₂ s (H ++ [.above (.request rq), .up (.never f)])

end Chain

end Calls
end Machines
