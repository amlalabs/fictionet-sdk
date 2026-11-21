module
public import FictionetCore
public import Machine
public import Stack
@[expose] public section

/-! The demux: where one item goes.

The theorems are over the translation of `core/src/stack/demux.rs`. The
routes' machines, the lower machine's items and the source the demux reads
are arbitrary.

The spec of the demux going up is one sentence: an item numbered `N` goes to
the machine registered under `N` and to no other.

A route is stepped on a source that holds at most one item
(`endpoints::One`), and that source is a lawful one (`one_refines`): it
shows the item it gives, as every source a machine's proof is stated over
must. The route that claims the number of the item the lower machine shows,
and has room for that item, is stepped on a source holding that item, which
the demux moved out of the lower machine. Every other route is stepped on an
empty source, and only when its own work is waiting (`offer_spec`).

For three routes in a tuple, `step_three` states the whole step from below:
which route is given the item, which are stepped on nothing, what the lower
machine is left with, and the notice held for an item no route claims.
`given_three` is the sentence itself: the item is given to at most one
route, and that route is registered under the item's number. When two
routes are registered under one number, the first one claims it.

The room question carries the item: the demux answers it with the room of
the route that claims the item, or with its notice slot when no route does
(`room_for_three`). So a full route whose item is at the front of the lower
machine is not work for the stack while another route has room. -/

open Aeneas Aeneas.Std Result
open fictionet_core

namespace Machines.Demux

/-! ## The source a route is stepped on -/

/-- A source of at most one item, as an outlet: it gives its item once. -/
def oneOutlet (T : Type) : Outlet (Option T) T where
  K := Nat
  rank := ⟨(· < ·), Nat.lt_wfRel.wf, Nat.lt_trans⟩
  measure o := if o.isSome then 1 else 0
  give o x o' := x = o ∧ o' = none
  holds o := o ≠ none
  some_lt := by
    rintro o o' x ⟨rfl, rfl⟩
    simp
  some_holds := by
    rintro o o' x ⟨rfl, rfl⟩
    simp
  none_same := by
    rintro o o' ⟨rfl, rfl⟩
    simp

/-- The source a route is stepped on gives the one item it holds, shows it
where it sits before that, and drops it with `discard` as `next` does. -/
theorem one_refines (T : Type) :
    SourceRefines (endpoints.One.Insts.Fictionet_coreSource T) (oneOutlet T) (· = ·) := by
  refine ⟨?_, ready_default rfl rfl, ?_⟩
  · rintro s b rfl
    refine ⟨s, none, none, ?_, ⟨rfl, rfl⟩, rfl⟩
    cases s <;> rfl
  · rintro s b rfl
    refine ⟨s, none, ?_, rfl, ?_⟩
    · cases s <;> rfl
    · cases s <;> rfl

/-! ## One offer -/

section Offer

variable {P S M : Type} (src : Source S (stack.Up P))
  (sm : SM M (stack.Up P)) (rm : Room M (stack.Up P)) (wk : Wake M)

/-- What one offer did to a route: when `stepped`, the route was stepped
once on a source that holds `o` and nothing else; otherwise it is as it
was. -/
def Turn (m : M) (now : Time) (stepped : Bool) (o : Option (stack.Up P)) (m' : M) : Prop :=
  if stepped = true then
    ∃ r g, sm.step (endpoints.One.Insts.Fictionet_coreSource (stack.Up P)) m now o =
      ok (r, m', g)
  else m' = m

/-- Whether the inputs show an item the route has room for. -/
def shown (room : stack.Up P → Bool) (fo : Option (stack.Up P)) : Bool :=
  match fo with
  | some x => room x
  | none => false

/-- Whether an offer gives the route the item: the offer is of the route's
number, and the route has room for the item the inputs show. -/
def gives (n : U8) (prot : Option U8) (room : stack.Up P → Bool)
    (fo : Option (stack.Up P)) : Bool :=
  decide (prot = some n) && shown room fo

theorem fits_spec {m : M} {s : S} {fo : Option (stack.Up P)} (room : stack.Up P → Bool)
    (hroom : ∀ x, rm.room_for m x = ok (room x)) (hf : src.front s = ok fo) :
    stack.demux.fits rm src m s = ok (shown room fo) := by
  cases fo <;> simp [stack.demux.fits, shown, hf, hroom]

theorem claimed_spec (prot : Option U8) (n : U8) :
    (match prot with | none => ok false | some carried => ok (decide (carried = n)) :
      Result Bool) = ok (decide (prot = some n)) := by
  cases prot <;> simp

/-- One offer of the item the inputs show to the route that claims `n`. It
says whether the route claims the offered number. If the route claims it and
has room for the item, the item is moved out of the inputs and the route is
stepped on a source that holds it alone. Otherwise the inputs are as they
were, and the route is stepped, on a source that holds nothing, only when
its own work is waiting. -/
theorem offer_spec {n : U8} {m : M} {now : Time} {prot : Option U8} {s s₁ : S}
    {fo : Option (stack.Up P)} {w : Option Time} {d : Bool} (room : stack.Up P → Bool)
    (hroom : ∀ x, rm.room_for m x = ok (room x)) (hw : wk.wake m = ok w)
    (hd : Time.due w now = ok d)
    (hstep : ∀ o, ∃ r m' g,
      sm.step (endpoints.One.Insts.Fictionet_coreSource (stack.Up P)) m now o = ok (r, m', g))
    (hf : src.front s = ok fo) (hn : gives n prot room fo = true → src.next s = ok (fo, s₁)) :
    ∃ did m' s', stack.demux.offer sm rm wk src n m now prot s =
        ok (⟨decide (prot = some n), did⟩, m', s') ∧
      s' = (if gives n prot room fo then s₁ else s) ∧
      Turn sm m now (d || gives n prot room fo)
        (if gives n prot room fo then fo else none) m' := by
  have hfits := fits_spec src rm room hroom hf
  obtain ⟨r₁, m₁, g₁, e₁⟩ := hstep fo
  obtain ⟨r₀, m₀, g₀, e₀⟩ := hstep none
  cases hg : gives n prot room fo with
  | true =>
    have hnext := hn hg
    refine ⟨decide (r₁ = some now), m₁, s₁, ?_, by simp, ?_⟩
    · cases prot with
      | none => simp [gives] at hg
      | some c =>
        simp only [gives, Option.some.injEq, Bool.and_eq_true, decide_eq_true_eq] at hg
        obtain ⟨rfl, hs⟩ := hg
        simp [stack.demux.offer, hfits, hw, hd, hs, hnext, e₁, busy_spec]
    · simp only [Turn, Bool.or_true, ↓reduceIte]
      exact ⟨r₁, g₁, e₁⟩
  | false =>
    cases d with
    | true =>
      refine ⟨decide (r₀ = some now), m₀, s, ?_, by simp, ?_⟩
      · cases prot with
        | none => simp [stack.demux.offer, hfits, hw, hd, e₀, busy_spec]
        | some c =>
          by_cases hcn : c = n
          · subst hcn
            have hs : shown room fo = false := by simpa [gives] using hg
            simp [stack.demux.offer, hfits, hw, hd, hs, e₀, busy_spec]
          · simp [stack.demux.offer, hfits, hw, hd, hcn, e₀, busy_spec]
      · simp only [Turn, Bool.true_or, ↓reduceIte]
        exact ⟨r₀, g₀, e₀⟩
    | false =>
      refine ⟨false, m, s, ?_, by simp, by simp [Turn]⟩
      cases prot with
      | none => simp [stack.demux.offer, hfits, hw, hd]
      | some c =>
        by_cases hcn : c = n
        · subst hcn
          have hs : shown room fo = false := by simpa [gives] using hg
          simp [stack.demux.offer, hfits, hw, hd, hs]
        · simp [stack.demux.offer, hfits, hw, hd, hcn]

/-- An offer that does not give the route the item leaves the inputs as
they were, and steps the route on an empty source when its work is
waiting. -/
theorem offer_skip {n : U8} {m : M} {now : Time} {prot : Option U8} {s : S}
    {fo : Option (stack.Up P)} {w : Option Time} {d : Bool} (room : stack.Up P → Bool)
    (hroom : ∀ x, rm.room_for m x = ok (room x)) (hw : wk.wake m = ok w)
    (hd : Time.due w now = ok d)
    (hstep : ∀ o, ∃ r m' g,
      sm.step (endpoints.One.Insts.Fictionet_coreSource (stack.Up P)) m now o = ok (r, m', g))
    (hf : src.front s = ok fo) (hg : gives n prot room fo = false) :
    ∃ did m', stack.demux.offer sm rm wk src n m now prot s =
        ok (⟨decide (prot = some n), did⟩, m', s) ∧ Turn sm m now d none m' := by
  obtain ⟨did, m', s', e, es, t⟩ :=
    offer_spec src sm rm wk (s₁ := s) room hroom hw hd hstep hf (fun h => by
      rw [hg] at h
      cases h)
  rw [hg] at es t
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_false] at es t
  subst es
  exact ⟨did, m', e, t⟩

/-- An offer that gives the route the item `x` the inputs show moves it out
of them, and steps the route on a source that holds `x` alone. -/
theorem offer_take {n : U8} {m : M} {now : Time} {prot : Option U8} {s s₁ : S}
    {x : stack.Up P} {w : Option Time} {d : Bool} (room : stack.Up P → Bool)
    (hroom : ∀ y, rm.room_for m y = ok (room y)) (hw : wk.wake m = ok w)
    (hd : Time.due w now = ok d)
    (hstep : ∀ o, ∃ r m' g,
      sm.step (endpoints.One.Insts.Fictionet_coreSource (stack.Up P)) m now o = ok (r, m', g))
    (hf : src.front s = ok (some x)) (hn : src.next s = ok (some x, s₁))
    (hg : gives n prot room (some x) = true) :
    ∃ did m', stack.demux.offer sm rm wk src n m now prot s =
        ok (⟨decide (prot = some n), did⟩, m', s₁) ∧ Turn sm m now true (some x) m' := by
  obtain ⟨did, m', s', e, es, t⟩ :=
    offer_spec src sm rm wk (s₁ := s₁) room hroom hw hd hstep hf (fun _ => hn)
  rw [hg] at es t
  simp only [↓reduceIte, Bool.or_true] at es t
  subst es
  exact ⟨did, m', e, t⟩

end Offer

/-! ## The step from below, after the routes' offer -/

/-- The demux's step from below is its routes' offer of the item the
inputs show, numbered `p`. When no route claims `p` and no number is held,
the item is then dropped from the inputs and `p` held; otherwise the inputs
are what the offer left. -/
theorem step_of_offer {P S R : Type} (rt : stack.demux.Routed P) (src : Source S (stack.Up P))
    (asc : stack.demux.Ascend R P) (wk : Wake R) (d : stack.demux.Demux R) {now : Time}
    {s s' s₀ : S} {p : U8} {pass : stack.demux.Pass} {t : R}
    (hc : stack.demux.carried rt src s = ok (some p))
    (ho : asc.offer src d.routes now (some p) s = ok (pass, t, s'))
    (hw : ∀ t, ∃ w, wk.wake t = ok w)
    (hd : (!pass.claimed && d.notice.isNone) = true → src.discard s' = ok s₀) :
    ∃ w, stack.demux.Demux.Insts.Fictionet_coreSMUp.step rt asc wk src d now s =
      ok (w, ⟨t, if (!pass.claimed && d.notice.isNone) = true then some p else d.notice,
          d.turn⟩,
        if (!pass.claimed && d.notice.isNone) = true then s₀ else s') := by
  obtain ⟨w, ew⟩ := hw t
  cases hcl : pass.claimed <;> cases hn : d.notice <;> cases hdid : pass.did <;>
    simp [stack.demux.Demux.Insts.Fictionet_coreSMUp.step, hc, ho, hcl, hn, hdid, ew,
      core.option.Option.is_some, core.option.Option.is_none, hd]

/-! ## Three routes -/

section Three

variable {P S MA MB MC : Type} (rt : stack.demux.Routed P) (src : Source S (stack.Up P))
  (NA NB NC : U8)
  (smA : SM MA (stack.Up P)) (rmA : Room MA (stack.Up P)) (wkA : Wake MA)
  (smB : SM MB (stack.Up P)) (rmB : Room MB (stack.Up P)) (wkB : Wake MB)
  (smC : SM MC (stack.Up P)) (rmC : Room MC (stack.Up P)) (wkC : Wake MC)

/-- The routes of `Demux<(On<NA, MA>, On<NB, MB>, On<NC, MC>)>`, as
translated. -/
abbrev routes : stack.demux.Ascend
    (stack.demux.On MA NA × stack.demux.On MB NB × stack.demux.On MC NC) P :=
  TupleABC.Insts.Fictionet_coreStackDemuxAscend
    (stack.demux.On.Insts.Fictionet_coreStackDemuxAscend NA smA rmA wkA)
    (stack.demux.On.Insts.Fictionet_coreStackDemuxAscend NB smB rmB wkB)
    (stack.demux.On.Insts.Fictionet_coreStackDemuxAscend NC smC rmC wkC)

/-- Their wake, as translated. -/
abbrev wakes : Wake (stack.demux.On MA NA × stack.demux.On MB NB × stack.demux.On MC NC) :=
  TupleABC.Insts.Fictionet_coreWake
    (stack.demux.On.Insts.Fictionet_coreWake NA wkA)
    (stack.demux.On.Insts.Fictionet_coreWake NB wkB)
    (stack.demux.On.Insts.Fictionet_coreWake NC wkC)

/-- Whether the first route is given the item numbered `p`: it is
registered under `p` and has room for the item. -/
def givenA (p : U8) (roomA : Bool) : Bool := decide (p = NA) && roomA

/-- Whether the second route is given it: the route before it is not
registered under `p`, it is, and it has room. -/
def givenB (p : U8) (roomB : Bool) : Bool := decide (p ≠ NA) && decide (p = NB) && roomB

/-- Whether the third route is given it: neither route before it is
registered under `p`, it is, and it has room. -/
def givenC (p : U8) (roomC : Bool) : Bool :=
  decide (p ≠ NA) && decide (p ≠ NB) && decide (p = NC) && roomC

/-- An item numbered `p` goes to the machine registered under `p` and to no
other: each route it is given to is registered under `p`, and it is given to
at most one. -/
theorem given_three (p : U8) (ra rb rc : Bool) :
    (givenA NA p ra = true →
      NA = p ∧ givenB NA NB p rb = false ∧ givenC NA NB NC p rc = false) ∧
    (givenB NA NB p rb = true →
      NB = p ∧ givenA NA p ra = false ∧ givenC NA NB NC p rc = false) ∧
    (givenC NA NB NC p rc = true →
      NC = p ∧ givenA NA p ra = false ∧ givenB NA NB p rb = false) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · simp only [givenA, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.symm, by simp [givenB, h.1], by simp [givenC, h.1]⟩
  · simp only [givenB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.2.symm, by simp [givenA, h.1.1], by simp [givenC, h.1.2]⟩
  · simp only [givenC, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.2.symm, by simp [givenA, h.1.1.1], by simp [givenB, h.1.1.2]⟩

/-- The step from below of `Demux<(On<NA, MA>, On<NB, MB>, On<NC, MC>)>`,
when the lower machine shows an item `x` numbered `p`, and `next` gives that
item, as a lawful source's does.

The first route registered under `p` is given `x` when it has room for it:
it is stepped on a source that holds `x` alone, and `x` leaves the lower
machine. Every other route is stepped on a source that holds nothing, when
its own work is waiting, and is otherwise left as it was. When no route is
registered under `p` and no number is held, `x` is dropped from the lower
machine and `p` held as the notice. Otherwise `x` stays where it is. -/
theorem step_three {ma : MA} {mb : MB} {mc : MC} {notice : Option U8} {turn : Usize}
    {now : Time} {s s₁ s₀ : S} {x : stack.Up P} {p : U8} {fo₁ : Option (stack.Up P)}
    {wa wb wc : Option Time} {da db dc : Bool}
    (roomA roomB roomC : stack.Up P → Bool)
    (hf : src.front s = ok (some x)) (hp : rt.protocol x = ok p)
    (hn : src.next s = ok (some x, s₁)) (hf₁ : src.front s₁ = ok fo₁)
    (hdiscard : src.discard s = ok s₀)
    (hra : ∀ y, rmA.room_for ma y = ok (roomA y)) (hwa : wkA.wake ma = ok wa)
    (hda : Time.due wa now = ok da)
    (hsa : ∀ o, ∃ r m' g, smA.step (endpoints.One.Insts.Fictionet_coreSource (stack.Up P)) ma
      now o = ok (r, m', g))
    (hrb : ∀ y, rmB.room_for mb y = ok (roomB y)) (hwb : wkB.wake mb = ok wb)
    (hdb : Time.due wb now = ok db)
    (hsb : ∀ o, ∃ r m' g, smB.step (endpoints.One.Insts.Fictionet_coreSource (stack.Up P)) mb
      now o = ok (r, m', g))
    (hrc : ∀ y, rmC.room_for mc y = ok (roomC y)) (hwc : wkC.wake mc = ok wc)
    (hdc : Time.due wc now = ok dc)
    (hsc : ∀ o, ∃ r m' g, smC.step (endpoints.One.Insts.Fictionet_coreSource (stack.Up P)) mc
      now o = ok (r, m', g))
    (hwake : ∀ t, ∃ w, (wakes NA NB NC wkA wkB wkC).wake t = ok w) :
    ∃ w ma' mb' mc' notice' s',
      stack.demux.Demux.Insts.Fictionet_coreSMUp.step rt
          (routes NA NB NC smA rmA wkA smB rmB wkB smC rmC wkC) (wakes NA NB NC wkA wkB wkC)
          src { routes := (ma, mb, mc), notice, turn } now s =
        ok (w, { routes := (ma', mb', mc'), notice := notice', turn }, s') ∧
      Turn smA ma now (da || givenA NA p (roomA x))
        (if givenA NA p (roomA x) then some x else none) ma' ∧
      Turn smB mb now (db || givenB NA NB p (roomB x))
        (if givenB NA NB p (roomB x) then some x else none) mb' ∧
      Turn smC mc now (dc || givenC NA NB NC p (roomC x))
        (if givenC NA NB NC p (roomC x) then some x else none) mc' ∧
      ((givenA NA p (roomA x) || givenB NA NB p (roomB x) || givenC NA NB NC p (roomC x)) =
          true → s' = s₁ ∧ notice' = notice) ∧
      (p ≠ NA ∧ p ≠ NB ∧ p ≠ NC ∧ notice = none → s' = s₀ ∧ notice' = some p) ∧
      ((givenA NA p (roomA x) || givenB NA NB p (roomB x) || givenC NA NB NC p (roomC x)) =
          false → (p = NA ∨ p = NB ∨ p = NC ∨ notice ≠ none) → s' = s ∧ notice' = notice) := by
  have hc : stack.demux.carried rt src s = ok (some p) := by
    simp [stack.demux.carried, hf, hp]
  by_cases hpa : p = NA
  · subst hpa
    cases hrx : roomA x with
    | false =>
      -- The first route claims `p` and has no room: the item stays.
      obtain ⟨dA, ma', eA, tA⟩ := offer_skip src smA rmA wkA (n := p) (prot := some p) roomA hra
        hwa hda hsa hf (by simp [gives, shown, hrx])
      obtain ⟨dB, mb', eB, tB⟩ := offer_skip src smB rmB wkB (n := NB) (prot := none) roomB hrb
        hwb hdb hsb hf (by simp [gives])
      obtain ⟨dC, mc', eC, tC⟩ := offer_skip src smC rmC wkC (n := NC) (prot := none) roomC hrc
        hwc hdc hsc hf (by simp [gives])
      obtain ⟨w, ew⟩ := step_of_offer rt src (routes p NB NC smA rmA wkA smB rmB wkB smC rmC wkC)
        (wakes p NB NC wkA wkB wkC) { routes := (ma, mb, mc), notice, turn } (s₀ := s₀)
        (now := now) (s' := s)
        (pass := ⟨true, dA || dB || dC⟩) (t := (ma', mb', mc')) hc
        (by simp [TupleABC.Insts.Fictionet_coreStackDemuxAscend.offer,
          stack.demux.On.Insts.Fictionet_coreStackDemuxAscend.offer, eA, eB, eC,
          stack.demux.after, stack.demux.Pass.or]) hwake (by simp)
      refine ⟨w, ma', mb', mc', notice, s, by simpa using ew, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [givenA] using tA
      · simpa [givenB] using tB
      · simpa [givenC] using tC
      · simp [givenA, givenB, givenC]
      · simp
      · simp
    | true =>
      -- The first route claims `p` and has room: it takes the item.
      obtain ⟨dA, ma', eA, tA⟩ := offer_take src smA rmA wkA (n := p) (prot := some p) roomA hra
        hwa hda hsa hf hn (by simp [gives, shown, hrx])
      obtain ⟨dB, mb', eB, tB⟩ := offer_skip src smB rmB wkB (n := NB) (prot := none) roomB hrb
        hwb hdb hsb hf₁ (by simp [gives])
      obtain ⟨dC, mc', eC, tC⟩ := offer_skip src smC rmC wkC (n := NC) (prot := none) roomC hrc
        hwc hdc hsc hf₁ (by simp [gives])
      obtain ⟨w, ew⟩ := step_of_offer rt src (routes p NB NC smA rmA wkA smB rmB wkB smC rmC wkC)
        (wakes p NB NC wkA wkB wkC) { routes := (ma, mb, mc), notice, turn } (s₀ := s₀)
        (now := now) (s' := s₁)
        (pass := ⟨true, dA || dB || dC⟩) (t := (ma', mb', mc')) hc
        (by simp [TupleABC.Insts.Fictionet_coreStackDemuxAscend.offer,
          stack.demux.On.Insts.Fictionet_coreStackDemuxAscend.offer, eA, eB, eC,
          stack.demux.after, stack.demux.Pass.or]) hwake (by simp)
      refine ⟨w, ma', mb', mc', notice, s₁, by simpa using ew, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [givenA] using tA
      · simpa [givenB] using tB
      · simpa [givenC] using tC
      · simp
      · simp
      · simp [givenA]
  · obtain ⟨dA, ma', eA, tA⟩ := offer_skip src smA rmA wkA (n := NA) (prot := some p) roomA hra
      hwa hda hsa hf (by simp [gives, hpa])
    by_cases hpb : p = NB
    · subst hpb
      cases hrx : roomB x with
      | false =>
        -- The second route claims `p` and has no room: the item stays.
        obtain ⟨dB, mb', eB, tB⟩ := offer_skip src smB rmB wkB (n := p) (prot := some p) roomB
          hrb hwb hdb hsb hf (by simp [gives, shown, hrx])
        obtain ⟨dC, mc', eC, tC⟩ := offer_skip src smC rmC wkC (n := NC) (prot := none) roomC
          hrc hwc hdc hsc hf (by simp [gives])
        obtain ⟨w, ew⟩ := step_of_offer rt src
          (routes NA p NC smA rmA wkA smB rmB wkB smC rmC wkC) (wakes NA p NC wkA wkB wkC)
          { routes := (ma, mb, mc), notice, turn } (s₀ := s₀)
          (now := now) (s' := s)
          (pass := ⟨true, dA || dB || dC⟩) (t := (ma', mb', mc')) hc
          (by simp [TupleABC.Insts.Fictionet_coreStackDemuxAscend.offer,
            stack.demux.On.Insts.Fictionet_coreStackDemuxAscend.offer, eA, eB, eC,
            stack.demux.after, stack.demux.Pass.or, hpa]) hwake (by simp)
        refine ⟨w, ma', mb', mc', notice, s, by simpa using ew, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simpa [givenA, hpa] using tA
        · simpa [givenB, hpa] using tB
        · simpa [givenC] using tC
        · simp [givenA, givenB, givenC, hpa]
        · simp
        · simp
      | true =>
        -- The second route claims `p` and has room: it takes the item.
        obtain ⟨dB, mb', eB, tB⟩ := offer_take src smB rmB wkB (n := p) (prot := some p) roomB
          hrb hwb hdb hsb hf hn (by simp [gives, shown, hrx])
        obtain ⟨dC, mc', eC, tC⟩ := offer_skip src smC rmC wkC (n := NC) (prot := none) roomC
          hrc hwc hdc hsc hf₁ (by simp [gives])
        obtain ⟨w, ew⟩ := step_of_offer rt src
          (routes NA p NC smA rmA wkA smB rmB wkB smC rmC wkC) (wakes NA p NC wkA wkB wkC)
          { routes := (ma, mb, mc), notice, turn } (s₀ := s₀)
          (now := now) (s' := s₁)
          (pass := ⟨true, dA || dB || dC⟩) (t := (ma', mb', mc')) hc
          (by simp [TupleABC.Insts.Fictionet_coreStackDemuxAscend.offer,
            stack.demux.On.Insts.Fictionet_coreStackDemuxAscend.offer, eA, eB, eC,
            stack.demux.after, stack.demux.Pass.or, hpa]) hwake (by simp)
        refine ⟨w, ma', mb', mc', notice, s₁, by simpa using ew, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simpa [givenA, hpa] using tA
        · simpa [givenB, hpa] using tB
        · simpa [givenC] using tC
        · simp
        · simp
        · simp [givenB, hpa]
    · obtain ⟨dB, mb', eB, tB⟩ := offer_skip src smB rmB wkB (n := NB) (prot := some p) roomB
        hrb hwb hdb hsb hf (by simp [gives, hpb])
      by_cases hpc : p = NC
      · subst hpc
        cases hrx : roomC x with
        | false =>
          -- The third route claims `p` and has no room: the item stays.
          obtain ⟨dC, mc', eC, tC⟩ := offer_skip src smC rmC wkC (n := p) (prot := some p) roomC
            hrc hwc hdc hsc hf (by simp [gives, shown, hrx])
          obtain ⟨w, ew⟩ := step_of_offer rt src
            (routes NA NB p smA rmA wkA smB rmB wkB smC rmC wkC) (wakes NA NB p wkA wkB wkC)
            { routes := (ma, mb, mc), notice, turn } (s₀ := s₀)
            (now := now) (s' := s)
            (pass := ⟨true, dA || dB || dC⟩) (t := (ma', mb', mc')) hc
            (by simp [TupleABC.Insts.Fictionet_coreStackDemuxAscend.offer,
              stack.demux.On.Insts.Fictionet_coreStackDemuxAscend.offer, eA, eB, eC,
              stack.demux.after, stack.demux.Pass.or, hpa, hpb]) hwake (by simp)
          refine ⟨w, ma', mb', mc', notice, s, by simpa using ew, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simpa [givenA, hpa] using tA
          · simpa [givenB, hpb] using tB
          · simpa [givenC, hpa, hpb] using tC
          · simp [givenA, givenB, givenC, hpa, hpb]
          · simp
          · simp
        | true =>
          -- The third route claims `p` and has room: it takes the item.
          obtain ⟨dC, mc', eC, tC⟩ := offer_take src smC rmC wkC (n := p) (prot := some p) roomC
            hrc hwc hdc hsc hf hn (by simp [gives, shown, hrx])
          obtain ⟨w, ew⟩ := step_of_offer rt src
            (routes NA NB p smA rmA wkA smB rmB wkB smC rmC wkC) (wakes NA NB p wkA wkB wkC)
            { routes := (ma, mb, mc), notice, turn } (s₀ := s₀)
            (now := now) (s' := s₁)
            (pass := ⟨true, dA || dB || dC⟩) (t := (ma', mb', mc')) hc
            (by simp [TupleABC.Insts.Fictionet_coreStackDemuxAscend.offer,
              stack.demux.On.Insts.Fictionet_coreStackDemuxAscend.offer, eA, eB, eC,
              stack.demux.after, stack.demux.Pass.or, hpa, hpb]) hwake (by simp)
          refine ⟨w, ma', mb', mc', notice, s₁, by simpa using ew, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simpa [givenA, hpa] using tA
          · simpa [givenB, hpb] using tB
          · simpa [givenC, hpa, hpb] using tC
          · simp
          · simp
          · simp [givenC, hpa, hpb]
      · -- No route claims `p`: the item is dropped when no number is held.
        obtain ⟨dC, mc', eC, tC⟩ := offer_skip src smC rmC wkC (n := NC) (prot := some p) roomC
          hrc hwc hdc hsc hf (by simp [gives, hpc])
        obtain ⟨w, ew⟩ := step_of_offer rt src
          (routes NA NB NC smA rmA wkA smB rmB wkB smC rmC wkC) (wakes NA NB NC wkA wkB wkC)
          { routes := (ma, mb, mc), notice, turn } (s₀ := s₀)
          (now := now) (s' := s)
          (pass := ⟨false, dA || dB || dC⟩) (t := (ma', mb', mc')) hc
          (by simp [TupleABC.Insts.Fictionet_coreStackDemuxAscend.offer,
            stack.demux.On.Insts.Fictionet_coreStackDemuxAscend.offer, eA, eB, eC,
            stack.demux.after, stack.demux.Pass.or, hpa, hpb, hpc]) hwake
          (fun _ => hdiscard)
        cases hno : notice with
        | none =>
          refine ⟨w, ma', mb', mc', some p, s₀, by simpa [hno] using ew, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simpa [givenA, hpa] using tA
          · simpa [givenB, hpb] using tB
          · simpa [givenC, hpc] using tC
          · simp [givenA, givenB, givenC, hpa, hpb, hpc]
          · simp
          · simp [hpa, hpb, hpc]
        | some q =>
          refine ⟨w, ma', mb', mc', some q, s, by simpa [hno] using ew, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simpa [givenA, hpa] using tA
          · simpa [givenB, hpb] using tB
          · simpa [givenC, hpc] using tC
          · simp [givenA, givenB, givenC, hpa, hpb, hpc]
          · simp
          · simp

/-- The room question, for an item numbered `p`, is the room of the first
route registered under `p`; when no route is, it is whether the notice slot
is empty. -/
theorem room_for_three {ma : MA} {mb : MB} {mc : MC} {notice : Option U8} {turn : Usize}
    {x : stack.Up P} {p : U8} {ra rb rc : Bool} (hp : rt.protocol x = ok p)
    (hra : rmA.room_for ma x = ok ra) (hrb : rmB.room_for mb x = ok rb)
    (hrc : rmC.room_for mc x = ok rc) :
    stack.demux.Demux.Insts.Fictionet_coreRoomUp.room_for rt
        (routes NA NB NC smA rmA wkA smB rmB wkB smC rmC wkC)
        { routes := (ma, mb, mc), notice, turn } x =
      ok (if p = NA then ra else if p = NB then rb else if p = NC then rc
        else notice.isNone) := by
  by_cases ha : p = NA
  · subst ha
    simp [stack.demux.Demux.Insts.Fictionet_coreRoomUp.room_for,
      TupleABC.Insts.Fictionet_coreStackDemuxAscend.room_for,
      stack.demux.On.Insts.Fictionet_coreStackDemuxAscend.room_for, hp, hra]
  · by_cases hb : p = NB
    · subst hb
      simp [stack.demux.Demux.Insts.Fictionet_coreRoomUp.room_for,
        TupleABC.Insts.Fictionet_coreStackDemuxAscend.room_for,
        stack.demux.On.Insts.Fictionet_coreStackDemuxAscend.room_for, hp, ha, hrb]
    · by_cases hc : p = NC
      · subst hc
        simp [stack.demux.Demux.Insts.Fictionet_coreRoomUp.room_for,
          TupleABC.Insts.Fictionet_coreStackDemuxAscend.room_for,
          stack.demux.On.Insts.Fictionet_coreStackDemuxAscend.room_for, hp, ha, hb, hrc]
      · cases notice <;> simp [stack.demux.Demux.Insts.Fictionet_coreRoomUp.room_for,
          TupleABC.Insts.Fictionet_coreStackDemuxAscend.room_for,
          stack.demux.On.Insts.Fictionet_coreStackDemuxAscend.room_for, hp, ha, hb, hc,
          core.option.Option.is_none]

end Three

/-- A demux that holds a number gives it down next, as `Unclaimed`, whatever
its routes are, and then holds none. -/
theorem unclaimed_given {R T : Type} (routes : stack.demux.Descend R T) {r : R} {p : U8}
    {turn : Usize} :
    stack.demux.Demux.Insts.Fictionet_coreSourceDownOutgoing.next routes
        { routes := r, notice := some p, turn } =
      ok (some (stack.demux.Outgoing.Unclaimed p), { routes := r, notice := none, turn }) := by
  simp [stack.demux.Demux.Insts.Fictionet_coreSourceDownOutgoing.next]

end Machines.Demux

#print axioms Machines.Demux.one_refines
#print axioms Machines.Demux.offer_spec
#print axioms Machines.Demux.step_of_offer
#print axioms Machines.Demux.given_three
#print axioms Machines.Demux.step_three
#print axioms Machines.Demux.room_for_three
#print axioms Machines.Demux.unclaimed_given
