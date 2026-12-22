module
public import FictionetCore
public import LayerJoin
import all FictionetCore.Groups.layer_Chain_Insts_Fictionet_coreLayerLayer_wake
import all FictionetCore.Groups.layer_Pair_Insts_Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable_wake
@[expose] public section

/-! # No deadline missed when polled

`LayerRfc.lean` states the required half of `Calls.MeetsRfc` call by call:
each call's events are timed at the call's clock and keep the log
finishable from it (`OnTime`), and the wake comes before every time the log
can be finished only before (`MeetsRfc.wake`). This file puts these
together as facts about a log at a time, and carries them through the
joins of `LayerJoin.lean`.

* `OnTimeAt r l T`: every event of the log is at `T` or before, and the log
  can still be finished by this side's own events at `T` or later. No
  deadline the RFC sets before `T` was missed. `OnTimeAt.step`: a call at
  `T` keeps it. `MeetsRfc.wait`: it holds at every later `T'` up to the
  wake; this is the one place the caller's duty is used, that the next call
  comes no later than the wake.
* `Stamped r g T l`, `Within Rel r g T`: within the calls made at one time
  `T`, the log is `g` grown by events timed at the clock `g` reads at `T`,
  and still finishable from that clock if `g` was. `MeetsRfc.lawfulWithin`
  and `MeetsRfc.answersWithin`: a layer that meets its RFC spec keeps it in
  every call at `T` (`Lawful` with the time guard `now = T`), so the joins
  keep it part by part (`chain_lawful`, `pair_lawful` take the guard).
* `Waits`, `MeetsRfc.waits`, `chain_wait`, `pair_wait`: a fact that moves
  from `T` to every `T'` up to the wake moves through a chain and a pair,
  since a join's wake is the least of its parts'.
* `DrivenReach`: the calls of a driven run, and the deferrals they made,
  each at a time no earlier than
  the one before and no later than the wake the state asked for (or at the
  time of the call before). -/

open Aeneas Aeneas.Std Result
open fictionet_core

namespace Machines
namespace Calls

/-! ## A log on time -/

section OnTimeAt

variable {E B U W D : Type} {r : Rfc E B U W D}

/-- Events timed at `t`, then more timed at `t`, are timed at `t`. -/
theorem at_append {t : Nat} {es es' : List E} (h : r.At t es) (h' : r.At t es') :
    r.At t (es ++ es') := by
  intro e he t' ht
  rcases List.mem_append.mp he with he | he
  · exact h e he t' ht
  · exact h' e he t' ht

/-- Events timed at `t` are no later than `t`. -/
theorem latest_le_at {t : Nat} {es : List E} (h : r.At t es) : r.latest es ≤ t := by
  rcases latest_le_of_at h with le | rfl
  · exact le
  · simp [Rfc.latest]

/-- No deadline was missed by `T`: every event of the log is at `T` or
before, and the log can still be finished by this side's own events at `T`
or later. -/
def OnTimeAt (r : Rfc E B U W D) (l : List E) (T : Nat) : Prop :=
  r.latest l ≤ T ∧ r.Recoverable l T

/-- The empty log, when the RFC asks nothing by time 0 of a side that did
nothing. -/
theorem OnTimeAt.start (h : r.Recoverable [] 0) : OnTimeAt r [] 0 :=
  ⟨by simp [Rfc.latest], h⟩

/-- A call at `now`, on a log with no deadline missed by the time it runs
at (`callTime now`), stamps its events with that time. -/
theorem OnTimeAt.clock {l : List E} {now : U64} (h : OnTimeAt r l (callTime now)) :
    r.clock l now = callTime now :=
  Nat.max_eq_left h.1

/-- A call at `T` whose events are timed at `T` and keep the log finishable
from `T` misses no deadline. -/
theorem OnTimeAt.step {l es : List E} {T : Nat} (h : OnTimeAt r l T) (at' : r.At T es)
    (on : OnTime r l es T T) : OnTimeAt r (l ++ es) T :=
  ⟨by rw [latest_append]; exact Nat.max_le.mpr ⟨h.1, latest_le_at at'⟩, on h.2⟩

/-- The wake comes before every deadline of the log: as `MeetsRfc.wake`
states it of a layer's log. -/
def WakeBefore (r : Rfc E B U W D) (l : List E) (w : U64) : Prop :=
  r.Recoverable l (r.latest l) → ∀ t, ¬ r.Recoverable l t → w.val ≠ U64.max ∧ w.val < t

/-- **Time may pass up to the wake.** With no deadline missed by `T` and a
wake that comes before every deadline of the log, none is missed by any
later `T'` no later than the wake. -/
theorem OnTimeAt.wait {l : List E} {w : U64} (k : WakeBefore r l w) {T T' : Nat}
    (good : OnTimeAt r l T) (le : T ≤ T') (before : T' ≤ w.val) : OnTimeAt r l T' := by
  refine ⟨Nat.le_trans good.1 le, ?_⟩
  refine Classical.byContradiction fun no => ?_
  have lt := (k (good.2.mono good.1) T' no).2
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le lt before)

/-- A wake no later than one that comes before every deadline does too. -/
theorem WakeBefore.le {l : List E} {w w' : U64} (k : WakeBefore r l w) (le : w'.val ≤ w.val) :
    WakeBefore r l w' := by
  intro hr t no
  obtain ⟨ne, lt⟩ := k hr t no
  have : w.val ≤ U64.max := by have := w.hmax; simp [U64.max, U64.numBits] at *; omega
  exact ⟨by omega, by omega⟩

end OnTimeAt

/-! ## One layer -/

section Layer

variable {S E B U W D Bl Ab Rq Rd Rf Ur Q A N K : Type}
  {m : layer.Takes S Bl Ab Rf Ur Rq Rd N K} {api : Api S Q A} {r : Rfc E B U W D}
  {rd : Reading B U W D (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)}
  {bound : Nat} {back : Rf → Bl → Prop} {backUp : Ur → Ab → Prop}
  {Rel : S → List E → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
  {sized : Rq → Nat → Prop} {sizedDown : Rd → Nat → Prop}

/-- **Time may pass up to the wake**, for a layer that meets its RFC spec. -/
theorem MeetsRfc.wait {al : Bool} {ev : Option (Bl → Prop)}
    (hm : MeetsRfc m api r rd bound back backUp Rel sized sizedDown al ev) {s : S}
    {l : List E} {h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} (rel : Rel s l h) {w : U64}
    (ew : m.LayerInst.wake s = ok w) {T T' : Nat} (good : OnTimeAt r l T) (le : T ≤ T')
    (before : T' ≤ w.val) : OnTimeAt r l T' := by
  obtain ⟨w', ew', k⟩ := hm.wake rel
  rw [ew] at ew'
  simp only [ok.injEq] at ew'
  subst ew'
  exact OnTimeAt.wait k good le before

/-- **An arrival on time.** An arrival at `now`, with no deadline missed by
`now`, returns and misses none, whether the record was taken or left. -/
theorem MeetsRfc.arrive_onTime (hm : MeetsRfc m api r rd bound back backUp Rel sized sizedDown)
    {s : S} {l : List E} {h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} (now : U64) (b : Bl)
    (rel : Rel s l h) (good : OnTimeAt r l (callTime now)) :
    ∃ a s' es h', m.arrive s now b = ok (a, s') ∧ (a ≠ .Held → Rel s' (l ++ es) h') ∧
      OnTimeAt r (l ++ es) (callTime now) := by
  obtain ⟨a, s', e, -, k⟩ := hm.arrive now b rel
  rw [good.clock] at k
  rcases k with ⟨es, rel', at', on, -⟩ | ⟨-, -, -, es, rel', at', on⟩
  · exact ⟨a, s', es, _, e, rel', good.step at' on⟩
  · exact ⟨a, s', es, _, e, fun _ => rel', good.step at' on⟩

/-- **A poll on time.** `prepare` at `now`, with no deadline missed by
`now`, misses none; when it answers no output, whatever was due by `now`
was done: the log can be finished from the next moment. -/
theorem MeetsRfc.prepare_onTime (hm : MeetsRfc m api r rd bound back backUp Rel sized sizedDown)
    {s : S} {l : List E} {h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} (now : U64) (rel : Rel s l h)
    (good : OnTimeAt r l (callTime now)) :
    ∃ o s' es, m.LayerInst.prepare s now = ok (o, s') ∧ Rel s' (l ++ es) h ∧
      OnTimeAt r (l ++ es) (callTime now) ∧ (o = none → r.Recoverable (l ++ es) (callTime now + 1)) := by
  obtain ⟨o, s', es, e, rel', at', some', none'⟩ := hm.prepare now rel
  rw [good.clock] at at' some' none'
  cases o with
  | some hd =>
    obtain ⟨-, -, on, -⟩ := some' hd rfl
    exact ⟨_, s', es, e, rel', good.step at' on, fun c => by cases c⟩
  | none =>
    obtain ⟨on, -⟩ := none' rfl
    have next := on good.2
    exact ⟨_, s', es, e, rel', good.step at' (fun _ => next.mono (Nat.le_succ _)), fun _ => next⟩

/-- The log `l` is `g` grown, within calls at `T`, by events timed at the
clock `g` reads at `T`, and finishable from that clock if `g` was. -/
def Stamped (r : Rfc E B U W D) (g : List E) (T : U64) (l : List E) : Prop :=
  ∃ es, l = g ++ es ∧ r.At (r.clock g T) es ∧ OnTime r g es (r.clock g T) (r.clock g T)

theorem Stamped.refl (g : List E) (T : U64) : Stamped r g T g :=
  ⟨[], by simp, ⟨fun e he => by simp at he, fun x => by simpa using x⟩⟩

/-- A call at `T` grows a stamped log by events timed at its clock, which is
`g`'s. -/
theorem Stamped.grow {g l es : List E} {T : U64} (hl : Stamped r g T l)
    (at' : r.At (r.clock l T) es) (on : OnTime r l es (r.clock l T) (r.clock l T)) :
    Stamped r g T (l ++ es) := by
  obtain ⟨es₀, rfl, at₀, on₀⟩ := hl
  rw [clock_append_at at₀] at at' on
  exact ⟨es₀ ++ es, by simp, at_append at₀ at', fun x => by simpa using on (on₀ x)⟩

/-- The same, for a poll that answers no output: what was due by the clock
was done. -/
theorem Stamped.grow_quiet {g l es : List E} {T : U64} (hl : Stamped r g T l)
    (at' : r.At (r.clock l T) es) (on : OnTime r l es (r.clock l T + 1) (r.clock l T)) :
    Stamped r g T (l ++ es) :=
  hl.grow at' fun x => (on x).mono (Nat.le_succ _)

/-- Within calls at `T` from the log `g`: the state is related to a log
stamped from `g` at `T`, and to what crossed. -/
def Within (Rel : S → List E → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop) (r : Rfc E B U W D)
    (g : List E) (T : U64) (s : S) (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) : Prop :=
  ∃ l, Rel s l h ∧ Stamped r g T l

theorem Within.start {g : List E} {T : U64} {s : S} {h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)}
    (rel : Rel s g h) : Within Rel r g T s h :=
  ⟨g, rel, Stamped.refl g T⟩

theorem Within.grow {g l es : List E} {T : U64} {s : S} {h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)}
    (hl : Stamped r g T l) (rel : Rel s (l ++ es) h) (at' : r.At (r.clock l T) es)
    (on : OnTime r l es (r.clock l T) (r.clock l T)) : Within Rel r g T s h :=
  ⟨_, rel, hl.grow at' on⟩

/-- `HeldThen` of the form, on a stamped log, keeps `Within`. -/
theorem HeldThen.within {s : S} {g l : List E} {h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} {T : U64}
    (k : HeldThen m r backUp Rel s l h T) (hl : Stamped r g T l) :
    HeldOn m backUp (Within Rel r g T) s h T where
  drop := by
    obtain ⟨s', es, e, r', at', on⟩ := k.drop
    exact ⟨s', e, Within.grow hl r' at' on⟩
  held := by
    obtain ⟨o, e, ko⟩ := k.held
    refine ⟨o, e, fun x hx => ?_⟩
    obtain ⟨⟨s', es, e', r', at', on⟩, kr⟩ := ko x hx
    refine ⟨⟨s', e', Within.grow hl r' at' on⟩, fun why hw => ?_⟩
    obtain ⟨k', ek, s'', es', er, r'', at'', on'⟩ := kr why hw
    exact ⟨k', ek, s'', er, Within.grow hl r'' at'' on'⟩

/-- **A layer keeps its form within an instant.** In every call at `T`, a
layer that meets its RFC spec keeps `Within` from any log: each call's
events are timed at the clock and keep the log finishable from it. -/
theorem MeetsRfc.lawfulWithin {al : Bool} {ev : Option (Bl → Prop)}
    (hm : MeetsRfc m api r rd bound back backUp Rel sized sizedDown al ev)
    (g : List E) (T : U64) :
    Lawful m api bound back backUp (Within Rel r g T) sized sizedDown (fun now => now = T)
      (fun _ _ => False) (evidenceOk ev) where
  arrive := by
    rintro s h now rfl b okb ⟨l, rel, hl⟩
    obtain ⟨a, s', e, hb, k⟩ := withArrivalEvidence_apply okb (hm.arrive now b rel)
    refine ⟨a, s', e, hb, ?_⟩
    rcases k with ⟨es, r', at', on, hk, -⟩ | ⟨da, -, -, es, r', at', on⟩
    · refine Or.inl ⟨[], fun hne => by simpa using Within.grow hl (r' hne) at' on, fun ha => ?_⟩
      have := (hk ha).within (hl.grow at' on)
      subst ha
      simpa [answer] using this
    · exact Or.inr ⟨da, Within.grow hl r' at' on⟩
  pull := by
    rintro s h now rfl ⟨l, rel, hl⟩
    obtain ⟨p, s', es, e, r', at', on, -⟩ := hm.pull now rel
    exact ⟨p, s', e, Within.grow hl r' at' on⟩
  call := by
    rintro s h now rfl q ha ⟨l, rel, hl⟩
    obtain ⟨x, s', es, e, r', at', on⟩ := hm.call now q ha rel
    exact ⟨x, s', e, Within.grow hl r' at' on⟩
  header := by
    rintro s h rq ⟨l, rel, hl⟩
    obtain ⟨o, prepared, e, related, stable, k, -, kn⟩ := hm.header rq rel
    refine ⟨o, prepared, e, ⟨l, related, hl⟩, stable, fun hd ho => ?_, fun f ho now hn => ?_⟩
    · obtain ⟨bd, bl, k, ku⟩ := k hd ho
      refine ⟨bd, bl, fun now hn out hl' hsz => ?_, fun f selected => ?_⟩
      · subst hn
        obtain ⟨s', out', es, ew, l', d', sd', r', at', on⟩ := k now out hl' hsz
        exact ⟨s', out', ew, l', d', sd', Within.grow hl r' at' on⟩
      · obtain ⟨g, eg, kg⟩ := ku f selected
        refine ⟨g, eg, fun now hn => ?_⟩
        subst hn
        obtain ⟨es, r', at', on⟩ := kg now
        exact Within.grow hl r' at' on
    · subst hn
      obtain ⟨es, r', at', on⟩ := kn f ho now
      exact Within.grow hl r' at' on
  want := by
    rintro s h now rfl rq ⟨l, rel, hl⟩
    obtain ⟨s', es, e, r', at', on⟩ := hm.want now rq rel
    exact ⟨s', e, Within.grow hl r' at' on⟩
  prepare := by
    rintro s h now rfl ⟨l, rel, hl⟩
    obtain ⟨o, s', es, e, r', at', ks, kn⟩ := hm.prepare now rel
    cases o with
    | none =>
      obtain ⟨on, -⟩ := kn rfl
      exact ⟨none, s', h, e, .refl h, ⟨_, r', hl.grow_quiet at' on⟩, fun hd ho => by cases ho⟩
    | some hd₀ =>
      obtain ⟨bd, sd, on, ke, ku, kd⟩ := ks hd₀ rfl
      have hl' := hl.grow at' on
      refine ⟨some hd₀, s', h, e, .refl h, ⟨_, r', hl'⟩, fun hd ho => ?_⟩
      obtain rfl := Option.some.inj ho
      refine ⟨bd, sd, fun out hlen => ?_, fun f => ?_, ?_⟩
      · obtain ⟨s'', out', es', ee, l', r'', at'', on'⟩ := ke out hlen
        exact ⟨s'', out', ee, l', Within.grow hl' r'' at'' on'⟩
      · obtain ⟨s'', es', eu, r'', at'', on'⟩ := ku f
        exact ⟨s'', eu, Within.grow hl' r'' at'' on'⟩
      · obtain ⟨s'', es', ed, r'', at'', on'⟩ := kd
        exact ⟨s'', ed, Within.grow hl' r''.1 at'' on'⟩
  unblocked := by
    rintro s h ⟨l, rel, hl⟩
    obtain ⟨s', e, r'⟩ := hm.unblocked rel
    exact ⟨s', e, l, r', hl⟩
  wake := by
    rintro s h ⟨l, rel, -⟩
    obtain ⟨w, e, -⟩ := hm.wake rel
    exact ⟨w, e⟩

/-- A layer that meets its RFC spec takes, in a call at `T`, a refusal of
what it handed up, keeping `Within`. -/
theorem MeetsRfc.answersWithin {al : Bool} {ev : Option (Bl → Prop)}
    (hm : MeetsRfc m api r rd bound back backUp Rel sized sizedDown al ev)
    (g : List E) (T : U64) :
    Answers m backUp (Within Rel r g T) (fun now => now = T) (evidenceOk ev) where
  refused := by
    rintro s h s' now rfl b x why okb ⟨l, rel, hl⟩ ea hb
    obtain ⟨a, s₁, e, -, k⟩ := withArrivalEvidence_apply okb (hm.arrive now b rel)
    rw [ea] at e
    simp only [ok.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    rcases k with ⟨es, -, at', on, -, k⟩ | ⟨c, -⟩
    · obtain ⟨s'', es', er, r'', at'', on'⟩ := k x rfl why hb
      exact ⟨s'', er, Within.grow (hl.grow at' on) (by simpa [answer] using r'') at'' on'⟩
    · cases c
  pulled := by
    rintro s h s' now rfl x why ⟨l, rel, hl⟩ ep hb
    obtain ⟨p, s₁, es, e, -, at', on, k⟩ := hm.pull now rel
    rw [ep] at e
    simp only [ok.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    obtain ⟨s'', es', er, r'', at'', on'⟩ := k x rfl why hb
    exact ⟨s'', er, Within.grow (hl.grow at' on) r'' at'' on'⟩

/-- A fact that holds at `T` holds at every `T'` from `T` up to the wake. -/
def Waits (m : layer.Takes S Bl Ab Rf Ur Rq Rd N K)
    (I : Nat → S → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop) : Prop :=
  ∀ {T T' : Nat} {s : S} {h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} {w : U64},
    I T s h → m.LayerInst.wake s = ok w → T ≤ T' → T' ≤ w.val → I T' s h

/-- The state related to the log `l`, with no deadline missed by `T`. -/
def AtTime (Rel : S → List E → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop) (r : Rfc E B U W D)
    (l : List E) (T : Nat) (s : S) (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) : Prop :=
  Rel s l h ∧ OnTimeAt r l T

/-- A layer that meets its RFC spec lets time pass up to its wake. -/
theorem MeetsRfc.waits {al : Bool} {ev : Option (Bl → Prop)}
    (hm : MeetsRfc m api r rd bound back backUp Rel sized sizedDown al ev)
    (l : List E) : Waits m (AtTime Rel r l) :=
  fun ⟨rel, good⟩ ew le before => ⟨rel, hm.wait rel ew good le before⟩

end Layer

/-! ## Through the joins -/

section Joins

variable {L U Bl Ab Ab' Rq Rq' Rd Rf Ur Ur' Q A Q' A' N KL KU : Type}
  {lo : layer.Takes L Bl Ab Rf Ur Rq Rd N KL} {up : layer.Takes U Ab Ab' Ur Ur' Rq' Rq N KU}
  {Lesson : Type} {tells : layer.Told L Lesson} {learns : layer.Learns U Lesson}
  {I₁ : Nat → L → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
  {I₂ : Nat → U → List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N) → Prop}

/-- **A chain waits as its parts do.** A chain's wake is the least of its
parts', so a fact of both parts that moves up to each part's wake moves up
to the chain's. -/
theorem chain_wait (w₁ : Waits lo I₁) (w₂ : Waits up I₂)
    (k₁ : ∀ {T s h}, I₁ T s h → ∃ w, lo.LayerInst.wake s = ok w)
    (k₂ : ∀ {T s h}, I₂ T s h → ∃ w, up.LayerInst.wake s = ok w) :
    Waits (chainT up lo tells learns) (fun T => ChainInv lo up (I₁ T) (I₂ T)) := by
  rintro T T' s H w ⟨h₁, h₂, i₁, i₂, rest⟩ ew le before
  obtain ⟨v₁, e₁⟩ := k₁ i₁
  obtain ⟨v₂, e₂⟩ := k₂ i₂
  have hw : T' ≤ v₁.val ∧ T' ≤ v₂.val := by
    by_cases c : v₁.val < v₂.val
    · simp [layer.Chain.Insts.Fictionet_coreLayerLayer.wake, e₁, e₂, c] at ew
      subst ew; omega
    · simp [layer.Chain.Insts.Fictionet_coreLayerLayer.wake, e₁, e₂, c] at ew
      subst ew; omega
  exact ⟨h₁, h₂, w₁ i₁ e₁ le hw.1, w₂ i₂ e₂ le hw.2, rest⟩

/-- A chain's wake returns when its parts' do. -/
theorem chain_wake_of
    (k₁ : ∀ {T s h}, I₁ T s h → ∃ w, lo.LayerInst.wake s = ok w)
    (k₂ : ∀ {T s h}, I₂ T s h → ∃ w, up.LayerInst.wake s = ok w) {T : Nat}
    {s : layer.Chain L U Rq' Rq N}
    {H : List (Ev Bl Ab' Rq' Ur' Rd Rf Q' A' N)} (inv : ChainInv lo up (I₁ T) (I₂ T) s H) :
    ∃ w, (chainT up lo tells learns).LayerInst.wake s = ok w := by
  obtain ⟨h₁, h₂, i₁, i₂, -⟩ := inv
  obtain ⟨v₁, e₁⟩ := k₁ i₁
  obtain ⟨v₂, e₂⟩ := k₂ i₂
  by_cases c : v₁.val < v₂.val
  · exact ⟨v₁, by simp [layer.Chain.Insts.Fictionet_coreLayerLayer.wake, e₁, e₂, c]⟩
  · exact ⟨v₂, by simp [layer.Chain.Insts.Fictionet_coreLayerLayer.wake, e₁, e₂, c]⟩

end Joins

section PairJoin

variable {A₀ B₀ Bl Ab₁ Ab₂ Rq₁ Rq₂ Ur₁ Ur₂ Rd Rf Q₁ Q₂ X₁ X₂ N KA KB : Type}
  {la : layer.Takes A₀ Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA} {lb : layer.Takes B₀ Bl Ab₂ Rf Ur₂ Rq₂ Rd N KB}
  {num : layer.Routed Bl}
  {IA : Nat → A₀ → List (Ev Bl Ab₁ Rq₁ Ur₁ Rd Rf Q₁ X₁ N) → Prop}
  {IB : Nat → B₀ → List (Ev Bl Ab₂ Rq₂ Ur₂ Rd Rf Q₂ X₂ N) → Prop}

/-- **A pair waits as its layers do.** A pair's wake is the least of its
layers'. -/
theorem pair_wait (wA : Waits la IA) (wB : Waits lb IB)
    (kA : ∀ {T s h}, IA T s h → ∃ w, la.LayerInst.wake s = ok w)
    (kB : ∀ {T s h}, IB T s h → ∃ w, lb.LayerInst.wake s = ok w) :
    Waits (pairT num lb la) (fun T => PairInv num (IA T) (IB T)) := by
  rintro T T' s H w ⟨h₁, h₂, i₁, i₂, mg⟩ ew le before
  obtain ⟨v₁, e₁⟩ := kA i₁
  obtain ⟨v₂, e₂⟩ := kB i₂
  have hw : T' ≤ v₁.val ∧ T' ≤ v₂.val := by
    by_cases c : v₁.val < v₂.val
    · simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.wake,
        e₁, e₂, c] at ew
      subst ew; omega
    · simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.wake,
        e₁, e₂, c] at ew
      subst ew; omega
  exact ⟨h₁, h₂, wA i₁ e₁ le hw.1, wB i₂ e₂ le hw.2, mg⟩

/-- A pair's wake returns when its layers' do. -/
theorem pair_wake_of
    (kA : ∀ {T s h}, IA T s h → ∃ w, la.LayerInst.wake s = ok w)
    (kB : ∀ {T s h}, IB T s h → ∃ w, lb.LayerInst.wake s = ok w) {T : Nat}
    {s : layer.Pair A₀ B₀ Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA Ab₂ Ur₂ Rq₂ Rd N KB Rq₂}
    {H : List (Ev Bl (layer.Either Ab₁ Ab₂) (layer.Either Rq₁ Rq₂) (layer.Either Ur₁ Ur₂) Rd
      (layer.PairRefusal Bl Rf) (layer.Either Q₁ Q₂) (layer.Either X₁ X₂) N)}
    (inv : PairInv num (IA T) (IB T) s H) : ∃ w, (pairT num lb la).LayerInst.wake s = ok w := by
  obtain ⟨h₁, h₂, i₁, i₂, -⟩ := inv
  obtain ⟨v₁, e₁⟩ := kA i₁
  obtain ⟨v₂, e₂⟩ := kB i₂
  by_cases c : v₁.val < v₂.val
  · exact ⟨v₁, by
      simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.wake,
        e₁, e₂, c]⟩
  · exact ⟨v₂, by
      simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.wake,
        e₁, e₂, c]⟩

end PairJoin

/-! ## A driven run -/

section Driven

variable {S Bl Ab Rq Rd Rf Ur Q A N K : Type}

/-- The states a driven run of calls brings a layer to from `s₀`, with the
time of the last call and the times of the deferrals the run made (`D`):
each call is at a time no earlier than the one before (clock readings never
go back) and no later than the wake the state before it asked for, or than
the time of the call before when that wake has passed. A deferral enters
`D` only by a call that made one (`CallKind.made`): the `deferred` call, or
a `prepare` inside which a join deferred one of its parts' outputs
(`inside`, the layer's `Lawful.inside`). -/
inductive DrivenReach (m : layer.Takes S Bl Ab Rf Ur Rq Rd N K) (api : Api S Q A)
    (backUp : Ur → Ab → Prop) (sized : Rq → Nat → Prop) (inside : S → U64 → Prop) (s₀ : S) :
    Nat → S → List Nat → Prop
  | start : DrivenReach m api backUp sized inside s₀ 0 s₀ []
  | step {T : Nat} {s s' : S} {now : U64} {D : List Nat} {k : CallKind} :
      DrivenReach m api backUp sized inside s₀ T s D → T ≤ callTime now →
      (∀ w : U64, m.LayerInst.wake s = ok w → callTime now ≤ max w.val T) →
      OneCall m api backUp sized now s s' k →
      DrivenReach m api backUp sized inside s₀ (callTime now) s' (D ++ k.made inside s now)

/-- A driven run is a run. -/
theorem DrivenReach.reach {m : layer.Takes S Bl Ab Rf Ur Rq Rd N K} {api : Api S Q A}
    {backUp : Ur → Ab → Prop} {sized : Rq → Nat → Prop} {inside : S → U64 → Prop} {s₀ s : S}
    {T : Nat} {D : List Nat}
    (run : DrivenReach m api backUp sized inside s₀ T s D) : Reach m api backUp s₀ sized s := by
  induction run with
  | start => exact .start
  | step _ _ _ c ih =>
    cases c with
    | arrive e hne => exact .arrive ih e hne
    | refused ea hb er => exact .refused ih ea hb er
    | release ea er => exact .release ih ea er
    | heldRefused ea eh hb ek er => exact .heldRefused ih ea eh hb ek er
    | call ha e => exact .call ih ha e
    | pull e => exact .pull ih e
    | pulledRefused ep hb er => exact .pulledRefused ih ep hb er
    | want e => exact .want ih e
    | prepare e => exact .prepare ih e
    | emit ep hl ee => exact .emit ih ep hl ee
    | unsent ep eu => exact .unsent ih ep eu
    | deferred ep ed => exact .deferred ih ep ed
    | wrap eh hl hsz ew => exact .wrap ih eh hl hsz ew

end Driven

#print axioms OnTimeAt.step
#print axioms OnTimeAt.wait
#print axioms MeetsRfc.wait
#print axioms MeetsRfc.arrive_onTime
#print axioms MeetsRfc.prepare_onTime
#print axioms MeetsRfc.lawfulWithin
#print axioms MeetsRfc.answersWithin
#print axioms MeetsRfc.waits
#print axioms chain_wait
#print axioms pair_wait
#print axioms DrivenReach.reach

end Calls
end Machines
