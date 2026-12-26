module

public import FictionetCoreExamples
public import CoreExamples.Top.DiscardExample
public import StackForm
public import LayerJoin.JoinResolutionParts
public import LayerJoin.Effect.LayerDefaults
public import LayerJoin.Effect.PairLearned
import all FictionetCore.Groups.layer_Chain
import all FictionetCore.Groups.layer_Chain_Insts_Fictionet_coreLayerLearns_learned
import all FictionetCore.Groups.layer_Pair
import all FictionetCoreExamples.Groups.discard_Discard_new
import all FictionetCoreExamples.Groups.discard_Rfc6335_Insts_Fictionet_core_examplesDiscardPorts_reserved
import all FictionetCoreExamples.Groups.quiet_stack_Middle_Insts_Fictionet_coreLayerLayerNoUnitNoUnitNoUnit_header
import all FictionetCoreExamples.Groups.quiet_stack_Middle_Insts_Fictionet_coreLayerLayerNoUnitNoUnitNoUnit_prepare
import all FictionetCoreExamples.Groups.quiet_stack_Middle_Insts_Fictionet_coreLayerLayerNoUnitNoUnitNoUnit_wake
import all FictionetCoreExamples.Groups.quiet_stack_Middle_Insts_Fictionet_coreLayerLearnsNoLesson_learned
import all FictionetCoreExamples.Groups.quiet_stack_Middle_Insts_Fictionet_coreLayerTakesANoUnitPacketNoUnitPairRefusalPacketNoUnitNoUnitNoUnitNoUnitTuple_pull
import all FictionetCoreExamples.Groups.quiet_stack_Middle_call
import all FictionetCoreExamples.Groups.quiet_stack_Top_Insts_Fictionet_coreLayerLayerNoUnitNoUnitNoUnit_header
import all FictionetCoreExamples.Groups.quiet_stack_Top_Insts_Fictionet_coreLayerLayerNoUnitNoUnitNoUnit_prepare
import all FictionetCoreExamples.Groups.quiet_stack_Top_Insts_Fictionet_coreLayerLayerNoUnitNoUnitNoUnit_wake
import all FictionetCoreExamples.Groups.quiet_stack_Top_Insts_Fictionet_coreLayerLearnsNoLesson_learned
import all FictionetCoreExamples.Groups.quiet_stack_Top_Insts_Fictionet_coreLayerTakesAPacketNoUnitNoUnitNoUnitNoUnitNoUnitNoUnitTuple_arrive
import all FictionetCoreExamples.Groups.quiet_stack_Top_Insts_Fictionet_coreLayerTakesAPacketNoUnitNoUnitNoUnitNoUnitNoUnitNoUnitTuple_pull
import all FictionetCoreExamples.Groups.quiet_stack_Top_call
import all FictionetCoreExamples.Groups.quiet_stack_new
import all FictionetCoreExamples.Groups.quiet_stack_Packet_Insts_Fictionet_coreLayerRouted_protocol

@[expose] public section

/-! # A four-layer stack: a top theorem in the shape `#stack_shape` accepts

`quiet_stack_meets_rfc`: the translated stack of
`core-examples/src/quiet_stack.rs`, `Chain<Discard, Chain<Middle, Pair<Top,
Top>>>`, started by its constructor with RFC 6335's ports on any port it
accepts, meets the stack form `Machines.Calls.StackMeetsRfc` with an API on
each layer that admits every call, and nothing assumed of the records, the
calls or the state.

Each quiet layer takes every record handed to it and counts it; its one call
answers the count (`countRfc`, the rule `discardRfc` states for the Discard
service). `quiet_meets`: any layer that does that meets `countRfc`. The
stack's theorem is `stack_meets_rfc` on the four layers' theorems.

`countRfc` is written here, so this theorem is an example of the shape, not
an RFC acceptance. `CoreExamplesAcceptance.lean` runs `#stack_shape` on it and on
variants that break one rule each. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_core_examples
open Machines Machines.Calls

namespace QuietStackExample

section Quiet

variable (Bl Ab Ur Rd Rf : Type)

/-- What crosses a quiet layer's sides. -/
abbrev Crossed :=
  Ev Bl Ab layer.NoUnit Ur Rd Rf quiet_stack.Count U64 layer.NoUnit

/-- A quiet layer's items, read as themselves. -/
abbrev B := Took Bl layer.NoUnit
abbrev U := Told Ab U64 layer.NoUnit
abbrev W := Asked layer.NoUnit Ur quiet_stack.Count
abbrev D := Item Rd Rf

/-- A quiet layer over what crosses its sides: every log is allowed whose
every answer to the call is the number of records taken before it, counted
up to `u64::MAX`; nothing is owed, so every log is finished. -/
def countRfc : Rfc (Crossed Bl Ab Ur Rd Rf) (B Bl) (U Ab) (W Ur) (D Rd Rf) where
  Allowed l := ∀ i x, l[i]? = some (Ev.up (Told.answer x)) →
    x.val = min (belows (l.take i)).length U64.max
  Finished _ := True
  below e := match e with
    | .below b => [Took.record b]
    | .unsent f => [Took.never f]
    | _ => []
  above e := match e with
    | .above w => [w]
    | _ => []
  up e := match e with
    | .up t => [t]
    | _ => []
  down e := match e with
    | .down d => [d]
    | _ => []
  time _ := none

variable {Bl Ab Ur Rd Rf}

/-- The layer's state, the log and what crossed: the log is what crossed,
allowed, and the count is the records taken. -/
abbrev Related {S : Type} (taken : S → U64) (s : S) (l h : List (Crossed Bl Ab Ur Rd Rf)) : Prop :=
  l = h ∧ (countRfc Bl Ab Ur Rd Rf).Allowed h ∧ (taken s).val = min (belows h).length U64.max

theorem forall₂_self {α : Type} (l : List α) : List.Forall₂ (fun x o => x = o) l l := by
  induction l with
  | nil => exact .nil
  | cons a l ih => exact .cons rfl ih

theorem tookBelow_id (done h : List (Crossed Bl Ab Ur Rd Rf)) :
    tookBelow (Reading.id (B Bl) (U Ab) (W Ur) (D Rd Rf)) done h =
      h.flatMap (countRfc Bl Ab Ur Rd Rf).below := by
  induction h generalizing done with
  | nil => rfl
  | cons e h ih =>
    cases e <;> simp only [tookBelow, ih, List.flatMap_cons] <;> rfl

theorem tookAbove_id (done h : List (Crossed Bl Ab Ur Rd Rf)) :
    tookAbove (Reading.id (B Bl) (U Ab) (W Ur) (D Rd Rf)) done h =
      h.flatMap (countRfc Bl Ab Ur Rd Rf).above := by
  induction h generalizing done with
  | nil => rfl
  | cons e h ih =>
    cases e <;> simp only [tookAbove, ih, List.flatMap_cons] <;> rfl

theorem ups_eq (h : List (Crossed Bl Ab Ur Rd Rf)) :
    ups h = h.flatMap (countRfc Bl Ab Ur Rd Rf).up := by
  induction h with
  | nil => rfl
  | cons e h ih => cases e <;> simp [countRfc, ih]

theorem downs_eq (h : List (Crossed Bl Ab Ur Rd Rf)) :
    downs h = h.flatMap (countRfc Bl Ab Ur Rd Rf).down := by
  induction h with
  | nil => rfl
  | cons e h ih => cases e <;> simp [countRfc, ih]

theorem kept {h : List (Crossed Bl Ab Ur Rd Rf)} (a : (countRfc Bl Ab Ur Rd Rf).Allowed h) :
    Kept (countRfc Bl Ab Ur Rd Rf) (Reading.id (B Bl) (U Ab) (W Ur) (D Rd Rf)) h h where
  allowed := a
  below := (tookBelow_id [] h).symm
  above := (tookAbove_id [] h).symm
  up := by rw [ups_eq]; exact forall₂_self _
  down := by rw [downs_eq]; exact forall₂_self _

/-- Every log can be finished: nothing is owed. -/
theorem recoverable (l : List (Crossed Bl Ab Ur Rd Rf)) (t : Nat) :
    (countRfc Bl Ab Ur Rd Rf).Recoverable l t :=
  ⟨[], by simp, by simp [Rfc.From], trivial⟩

theorem onTime (l es : List (Crossed Bl Ab Ur Rd Rf)) (t t' : Nat) :
    OnTime (countRfc Bl Ab Ur Rd Rf) l es t t' :=
  fun _ => recoverable _ _

theorem at_all (t : Nat) (es : List (Crossed Bl Ab Ur Rd Rf)) : (countRfc Bl Ab Ur Rd Rf).At t es := by
  intro e _ t' ht
  simp [countRfc] at ht

/-- Appending items whose answers are each the count before them keeps a
log allowed. -/
theorem allowed_append {h es : List (Crossed Bl Ab Ur Rd Rf)} (a : (countRfc Bl Ab Ur Rd Rf).Allowed h)
    (hes : ∀ i x, es[i]? = some (Ev.up (Told.answer x)) →
      x.val = min (belows (h ++ es.take i)).length U64.max) :
    (countRfc Bl Ab Ur Rd Rf).Allowed (h ++ es) := by
  intro i x hi
  by_cases lt : i < h.length
  · rw [List.getElem?_append_left lt] at hi
    rw [List.take_append_of_le_length (Nat.le_of_lt lt)]
    exact a i x hi
  · have le : h.length ≤ i := Nat.le_of_not_lt lt
    rw [List.getElem?_append_right le] at hi
    rw [List.take_append, List.take_of_length_le le]
    exact hes _ x hi

theorem allowed_nil : (countRfc Bl Ab Ur Rd Rf).Allowed [] := by
  intro i x hi
  simp at hi

/-- **A quiet layer meets `countRfc`.** A translated layer that takes
every record and counts it, sends nothing (it has no unit from above to
send, and `prepare` answers none), owes nothing up, never wakes, and whose
call answers the count, meets `countRfc` from every state `Related`
relates. -/
theorem quiet_meets {S K : Type}
    (m : layer.Takes S Bl Ab Rf Ur layer.NoUnit Rd layer.NoUnit K)
    (api : Api S quiet_stack.Count U64) (taken : S → U64)
    (back : Rf → Bl → Prop) (backUp : Ur → Ab → Prop)
    (harrive : ∀ s now b, ∃ s', m.arrive s now b = ok (.Done, s') ∧
      taken s' = core.num.U64.saturating_add (taken s) 1#u64)
    (hcall : ∀ s now q, api.call s now q = ok (taken s, s))
    (hpull : ∀ s now, m.pull s now = ok (.Nothing, s))
    (hprepare : ∀ s now, m.LayerInst.prepare s now = ok (none, s))
    (hunblocked : ∀ s, m.LayerInst.unblocked s = ok s)
    (hwake : ∀ s, m.LayerInst.wake s = ok core.num.U64.MAX) :
    MeetsRfc m api (countRfc Bl Ab Ur Rd Rf) (Reading.id (B Bl) (U Ab) (W Ur) (D Rd Rf)) 0 back
      backUp (Related taken) where
  kept := by
    rintro s l h ⟨rfl, a, -⟩
    exact kept a
  arrive := by
    rintro s l h now b ⟨rfl, a, count⟩
    obtain ⟨s', e, ht⟩ := harrive s now b
    refine ⟨.Done, s', e, trivial, Or.inl ⟨[.below b], fun _ => ⟨rfl, ?_, ?_⟩, at_all _ _, onTime _ _ _ _, ?_, ?_⟩⟩
    · refine allowed_append a ?_
      intro i x hi
      cases i <;> simp [answer] at hi
    · simp only [answer, belows_append, belows_cons, asBelow_below, Option.toList_some, belows_nil,
        List.append_nil, List.length_append, List.length_cons, List.length_nil]
      rw [ht, core.num.U64.saturating_add_val_eq]
      have h1 : (1#u64).val = 1 := rfl
      rw [h1, UScalar.max_UScalarTy_U64_eq]
      simp only [Nat.min_def] at count ⊢
      split_ifs at count ⊢ <;> omega
    · intro hheld
      cases hheld
    · intro x hx
      cases hx
  call := by
    rintro s l h now q - ⟨rfl, a, count⟩
    refine ⟨taken s, s, [.above (.call q), .up (.answer (taken s))], hcall s now q,
      ⟨rfl, ?_, ?_⟩, at_all _ _, onTime _ _ _ _⟩
    · refine allowed_append a ?_
      intro i x hi
      match i with
      | 0 => simp at hi
      | 1 =>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Ev.up.injEq, Told.answer.injEq] at hi
        subst hi
        simpa [belows_append] using count
      | _ + 2 => simp at hi
    · simpa [belows_append] using count
  pull := by
    rintro s l h now ⟨rfl, a, count⟩
    refine ⟨.Nothing, s, [], hpull s now, ?_, at_all _ _, onTime _ _ _ _, ?_⟩
    · simp only [pulled, List.append_nil]
      exact ⟨rfl, a, count⟩
    · intro x hx
      cases hx
  header := by
    intro s l h rq _
    cases rq
  want := by
    intro s l h now rq _
    cases rq
  prepare := by
    rintro s l h now ⟨rfl, a, count⟩
    refine ⟨none, s, [], hprepare s now, ?_, at_all _ _, ?_, ?_⟩
    · simp only [List.append_nil]
      exact ⟨rfl, a, count⟩
    · intro hd hhd
      cases hhd
    · intro _
      exact ⟨onTime _ _ _ _, fun _ => ⟨fun _ _ _ => id, fun _ _ _ _ => trivial⟩⟩
  unblocked := fun hr => ⟨_, hunblocked _, hr⟩
  wake := by
    intro s l h _
    exact ⟨core.num.U64.MAX, hwake s, fun _ t ht => absurd (recoverable l t) ht⟩
  progress := by
    refine ⟨fun _ => 0, fun _ => 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro s l h now s' _ hp
      rw [hpull] at hp
      simp at hp
    · intro s l h now s' _ _; exact Nat.le_refl _
    · intro s l h now s' _ _; exact Nat.le_refl _
    · intro s l h now s' s'' w _ _ _ hw hne _
      rw [hwake] at hw
      simp only [ok.injEq] at hw
      subst hw
      exact absurd (by simp [core.num.U64.MAX, U64.max_eq, U64.rMax]) hne
    · intro s l h now hd s' out s'' out' _ hp
      rw [hprepare] at hp
      simp at hp
    · intro s l h now hd s' f s'' _ hp
      rw [hprepare] at hp
      simp at hp

end Quiet

/-! ## The four layers -/

/-- The packets the middle layer hands up name their protocol. -/
abbrev num := quiet_stack.Packet.Insts.Fictionet_coreLayerRouted

/-- The translated middle layer. -/
abbrev middleOf :=
  quiet_stack.Middle.Insts.Fictionet_coreLayerTakesANoUnitPacketNoUnitPairRefusalPacketNoUnitNoUnitNoUnitNoUnitTuple

/-- The translated upper layer. -/
abbrev topOf :=
  quiet_stack.Top.Insts.Fictionet_coreLayerTakesAPacketNoUnitNoUnitNoUnitNoUnitNoUnitNoUnitTuple

/-- The middle layer's call, through the translated `Middle::call`. -/
def middleApi : Api quiet_stack.Middle quiet_stack.Count U64 where
  call s now q := do
    let x ← quiet_stack.Middle.call s now q
    ok (x, s)

/-- An upper layer's call, through the translated `Top::call`. -/
def topApi : Api quiet_stack.Top quiet_stack.Count U64 where
  call s now q := do
    let x ← quiet_stack.Top.call s now q
    ok (x, s)

/-- The middle layer's RFC spec. -/
abbrev middleRfc := countRfc layer.NoUnit quiet_stack.Packet
  (layer.PairRefusal quiet_stack.Packet layer.NoUnit) layer.NoUnit layer.NoUnit

/-- An upper layer's RFC spec. -/
abbrev topRfc := countRfc quiet_stack.Packet layer.NoUnit layer.NoUnit layer.NoUnit layer.NoUnit

theorem middle_meets (back : layer.NoUnit → layer.NoUnit → Prop)
    (backUp : layer.PairRefusal quiet_stack.Packet layer.NoUnit → quiet_stack.Packet → Prop) :
    MeetsRfc middleOf middleApi middleRfc (Reading.id (B _) (U _) (W _) (D _ _)) 0 back backUp
      (Related quiet_stack.Middle.taken) :=
  quiet_meets _ _ _ _ _
    (fun _ _ b => by cases b)
    (fun s now q => by cases q; simp [middleApi, quiet_stack.Middle.call])
    (fun s now => by
      simp [quiet_stack.Middle.Insts.Fictionet_coreLayerTakesANoUnitPacketNoUnitPairRefusalPacketNoUnitNoUnitNoUnitNoUnitTuple.pull])
    (fun s now => by
      simp [quiet_stack.Middle.Insts.Fictionet_coreLayerLayerNoUnitNoUnitNoUnit.prepare])
    (fun s => unblocked_default layer.NoUnit layer.NoUnit layer.NoUnit s)
    (fun s => by
      simp [quiet_stack.Middle.Insts.Fictionet_coreLayerLayerNoUnitNoUnitNoUnit.wake])

theorem top_meets (back : layer.NoUnit → quiet_stack.Packet → Prop)
    (backUp : layer.NoUnit → layer.NoUnit → Prop) :
    MeetsRfc topOf topApi topRfc (Reading.id (B _) (U _) (W _) (D _ _)) 0 back backUp
      (Related quiet_stack.Top.taken) :=
  quiet_meets _ _ _ _ _
    (fun s now b => ⟨⟨core.num.U64.saturating_add s.taken 1#u64⟩, by
      simp [quiet_stack.Top.Insts.Fictionet_coreLayerTakesAPacketNoUnitNoUnitNoUnitNoUnitNoUnitNoUnitTuple.arrive,
        lift], rfl⟩)
    (fun s now q => by cases q; simp [topApi, quiet_stack.Top.call])
    (fun s now => by
      simp [quiet_stack.Top.Insts.Fictionet_coreLayerTakesAPacketNoUnitNoUnitNoUnitNoUnitNoUnitNoUnitTuple.pull])
    (fun s now => by
      simp [quiet_stack.Top.Insts.Fictionet_coreLayerLayerNoUnitNoUnitNoUnit.prepare])
    (fun s => unblocked_default layer.NoUnit layer.NoUnit layer.NoUnit s)
    (fun s => by
      simp [quiet_stack.Top.Insts.Fictionet_coreLayerLayerNoUnitNoUnitNoUnit.wake])

/-! ## The stack -/

abbrev QuietState :=
  StackState discard.Discard quiet_stack.Middle quiet_stack.Top quiet_stack.Top
    quiet_stack.Packet layer.NoUnit layer.NoUnit layer.NoUnit layer.NoUnit layer.NoUnit
    layer.NoUnit layer.NoUnit layer.NoUnit layer.NoUnit layer.NoUnit Unit Unit

abbrev middleTell := quiet_stack.Middle.Insts.Fictionet_coreLayerToldNoLesson
abbrev discardTell := discard.Discard.Insts.Fictionet_coreLayerToldNoLesson

abbrev topRead := quiet_stack.Top.Insts.Fictionet_coreLayerLearnsNoLesson
abbrev upperPair := pairT num topOf topOf

abbrev pairRead :=
  layer.Pair.Insts.Fictionet_coreLayerLearns topOf topOf.LayerInst topOf num topRead topRead

abbrev middleRead :=
  layer.Chain.Insts.Fictionet_coreLayerLearns
    quiet_stack.Middle.Insts.Fictionet_coreLayerLearnsNoLesson upperPair upperPair.LayerInst middleOf
    middleTell pairRead

/-- What the constructor built: the Discard service it started on `port`
at the bottom, and the other three layers with nothing taken. -/
theorem new_parts {port : U16} {s₀ : QuietState}
    (start : quiet_stack.new DiscardExample.ports port = ok (some s₀)) :
    discard.Discard.new DiscardExample.ports port = ok (some s₀.lower) ∧
      s₀.upper.lower.taken = 0#u64 ∧ s₀.upper.upper.first.taken = 0#u64 ∧
      s₀.upper.upper.second.taken = 0#u64 := by
  have e := start
  simp only [quiet_stack.new, discard.Discard.new,
    discard.Rfc6335.Insts.Fictionet_core_examplesDiscardPorts.reserved, bind_ok] at e
  split at e
  · simp at e
  · simp only [layer.Pair.new, layer.Chain.new, bind_ok, Result.ok.injEq, Option.some.injEq] at e
    subst e
    refine ⟨?_, rfl, rfl, rfl⟩
    simp only [discard.Discard.new, discard.Rfc6335.Insts.Fictionet_core_examplesDiscardPorts.reserved,
      bind_ok]
    split
    · contradiction
    · rfl

/-- An upper layer keeps the trait default `failed_v6`, which does nothing;
its relation within the calls at `T` holds with the failure it took recorded. -/
theorem top_failed {g : List (Crossed quiet_stack.Packet layer.NoUnit layer.NoUnit layer.NoUnit layer.NoUnit)}
    {T : U64} {a : quiet_stack.Top}
    {h : List (Crossed quiet_stack.Packet layer.NoUnit layer.NoUnit layer.NoUnit layer.NoUnit)} (now : U64) (t : U128)
    (i : Within (Related quiet_stack.Top.taken) topRfc g T a h) :
    ∃ a', topOf.LayerInst.failed_v6 a now t = ok a' ∧
      Within (Related quiet_stack.Top.taken) topRfc g T a' (h ++ [.failed t.val]) := by
  obtain ⟨l, ⟨rfl, al, cnt⟩, st⟩ := i
  refine ⟨a, failed_v6_default layer.NoUnit layer.NoUnit layer.NoUnit a now t,
    l ++ [.failed t.val], ⟨rfl, allowed_append al ?_, ?_⟩, st.grow (at_all _ _) (onTime _ _ _ _)⟩
  · intro i x hi
    cases i <;> simp at hi
  · simpa [belows_append] using cnt

theorem quiet_stack_with_upper_refusal (port : U16) (s₀ : QuietState)
    (start : quiet_stack.new DiscardExample.ports port = ok (some s₀))
    (backUp : layer.NoUnit → layer.NoUnit → Prop) :
    ∃ Rel, Rel s₀ [] [] ∧
      StackMeetsRfc num DiscardExample.layerOf middleOf topOf topOf middleTell pairRead discardTell middleRead
        DiscardExample.discardApi middleApi topApi topApi DiscardExample.discardRfc
        (Reading.id DiscardExample.B DiscardExample.U DiscardExample.W DiscardExample.D) middleRfc
        (Reading.id (B _) (U _) (W _) (D _ _)) topRfc (Reading.id (B _) (U _) (W _) (D _ _)) topRfc
        (Reading.id (B _) (U _) (W _) (D _ _)) 0 0 0 0 (fun _ _ => True) (fun _ _ => True)
        (fun _ _ => True) backUp (fun _ _ => True) Rel := by
  obtain ⟨d, m, t₁, t₂⟩ := new_parts start
  refine stack_meets_rfc (valid₁ := fun _ => False) (valid₂ := fun _ => False)
    ?_ ?_ ?_ ?_ ?_ ?_ (DiscardExample.meets _ _) (middle_meets _ _) (top_meets _ _) (top_meets _ _)
    (by unfold PadsNothing; intro _ _ _ _ _ h; simp [quiet_stack.Middle.Insts.Fictionet_coreLayerLayerNoUnitNoUnitNoUnit.header] at h) (by unfold PadsNothing; intro _ _ _ _ _ h; simp [quiet_stack.Top.Insts.Fictionet_coreLayerLayerNoUnitNoUnitNoUnit.header] at h) (by unfold PadsNothing; intro _ _ _ _ _ h; simp [quiet_stack.Top.Insts.Fictionet_coreLayerLayerNoUnitNoUnitNoUnit.header] at h)
    (fun x => ⟨x.protocol, rfl⟩) (by simp) (fun _ _ => rfl) (fun _ _ => rfl)
    (DiscardExample.rel_start d)
    ⟨rfl, allowed_nil, by simp [m]⟩ ⟨rfl, allowed_nil, by simp [t₁]⟩ ⟨rfl, allowed_nil, by simp [t₂]⟩
  · intro g T
    apply JoinLessons.of_stutter
    · intro s
      cases s
      exact (pair_learned_effect (la := topOf) (lb := topOf) (num := num)).2 (.second
        (by simp [quiet_stack.Top.Insts.Fictionet_coreLayerLearnsNoLesson.learned])
        (by simp [quiet_stack.Top.Insts.Fictionet_coreLayerLearnsNoLesson.learned]))
  · intro g T
    apply JoinLessons.of_stutter
    · intro s
      cases s
      simp [layer.Chain.Insts.Fictionet_coreLayerLearns.learned,
        quiet_stack.Middle.Insts.Fictionet_coreLayerLearnsNoLesson.learned]
  · intro g T
    exact JoinCalls.defaults (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
  · intro g T
    exact JoinCalls.defaults (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
  · intro g T
    exact JoinResolution.pairUpper
      (fun {l _} i => ⟨none, l, take_failed_v6_default layer.NoUnit layer.NoUnit layer.NoUnit l,
        by simpa using i⟩)
      (resolving_v6_default layer.NoUnit layer.NoUnit layer.NoUnit)
      (fun now t _ _ _ i => top_failed now t i)
      (fun now t _ _ _ i => top_failed now t i)
  · intro g T
    exact JoinResolution.chainUpper
      (fun {l _} i => ⟨none, l, take_failed_v6_default layer.NoUnit layer.NoUnit layer.NoUnit l,
        by simpa using i⟩)
      (fun {l _} q i => ⟨none, l, resolving_v6_default layer.NoUnit layer.NoUnit layer.NoUnit l q,
        by simpa using i⟩)

/-- The translated stack meets the stack form from every state accepted by its constructor. -/
theorem quiet_stack_meets_rfc (port : U16) (s₀ : QuietState)
    (start : quiet_stack.new DiscardExample.ports port = ok (some s₀)) :
    ∃ Rel, Rel s₀ [] [] ∧
      StackMeetsRfc num DiscardExample.layerOf middleOf topOf topOf middleTell pairRead discardTell middleRead
        DiscardExample.discardApi middleApi topApi topApi DiscardExample.discardRfc
        (Reading.id DiscardExample.B DiscardExample.U DiscardExample.W DiscardExample.D) middleRfc
        (Reading.id (B _) (U _) (W _) (D _ _)) topRfc (Reading.id (B _) (U _) (W _) (D _ _)) topRfc
        (Reading.id (B _) (U _) (W _) (D _ _)) 0 0 0 0 (fun _ _ => True) (fun _ _ => True)
        (fun _ _ => True) (fun _ _ => True) (fun _ _ => True) Rel :=
  quiet_stack_with_upper_refusal port s₀ start (fun _ _ => True)

/-- The constructor's answer on RFC 863's port, 9. -/
theorem quiet_starts_port9 : ∃ s, quiet_stack.new DiscardExample.ports 9#u16 = ok (some s) := by
  obtain ⟨d, e⟩ := DiscardExample.discard_starts_port9
  unfold quiet_stack.new
  simp [e, layer.Pair.new, layer.Chain.new]

#print axioms quiet_stack_meets_rfc
#print axioms quiet_starts_port9

end QuietStackExample
