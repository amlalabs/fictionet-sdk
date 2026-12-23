module

public import FictionetCoreExamples
public import LayerRfc
public import LayerJoin.Effect.LayerDefaults
import all FictionetCoreExamples.Groups.discard_Discard_Insts_Fictionet_coreLayerLayerNoUnitNoUnitNoUnit_prepare
import all FictionetCoreExamples.Groups.discard_Discard_Insts_Fictionet_coreLayerLayerNoUnitNoUnitNoUnit_wake
import all FictionetCoreExamples.Groups.discard_Discard_Insts_Fictionet_coreLayerTakesASharedASliceU8NoUnitNoUnitNoUnitNoUnitNoUnitNoUnitTuple_arrive
import all FictionetCoreExamples.Groups.discard_Discard_Insts_Fictionet_coreLayerTakesASharedASliceU8NoUnitNoUnitNoUnitNoUnitNoUnitNoUnitTuple_pull
import all FictionetCoreExamples.Groups.discard_Discard_call
import all FictionetCoreExamples.Groups.discard_Discard_new
import all FictionetCoreExamples.Groups.discard_Rfc6335_Insts_Fictionet_core_examplesDiscardPorts_reserved

@[expose] public section

/-! # RFC 863's Discard service: a top theorem in the shape `#stack_shape` accepts

`discard_meets_rfc`: the translated `Discard` of `core-examples/src/discard.rs`,
started by its constructor with RFC 6335's ports (a trait-impl dictionary,
fixed by Rust's monomorphisation) on any port it accepts, meets `discardRfc` in
core's call form (`Machines.Calls.MeetsRfc`), with an API that admits every
call and nothing assumed of the records, the calls or the state. RFC 863:
"any data received is thrown away. No response is sent." The service takes
every record from below; its types give it nothing to hand up but answers
and nothing to hand down. `discardRfc` adds the rule of its one call: the
answer is the number of records taken before it, counted up to `u64::MAX`.

`discardRfc` is written here, so this theorem is an example of the shape, not
an RFC acceptance: `#rfc_acceptance` takes RFC specs from `rfc/` only.
`CoreExamplesAcceptance.lean` runs `#stack_shape` on it and on variants that break one
rule each.
-/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_core_examples
open Machines Machines.Calls

namespace DiscardExample

/-- What crosses the service's sides. -/
abbrev Crossed :=
  Ev (Slice U8) layer.NoUnit layer.NoUnit layer.NoUnit layer.NoUnit layer.NoUnit discard.Call U64
    layer.NoUnit

/-- The items of the RFC's sides, read as themselves. -/
abbrev B := Took (Slice U8) layer.NoUnit
abbrev U := Told layer.NoUnit U64 layer.NoUnit
abbrev W := Asked layer.NoUnit layer.NoUnit discard.Call
abbrev D := Item layer.NoUnit layer.NoUnit

/-- The Discard service over what crosses its sides: every log is allowed
whose every answer to the call is the number of records taken before it,
counted up to `u64::MAX`; nothing is owed, so every log is finished. -/
def discardRfc : Rfc Crossed B U W D where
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

/-- The service's one call, through the translated `Discard::call`. -/
def discardApi : Api discard.Discard discard.Call U64 where
  call s now q := do
    let x ← discard.Discard.call s now q
    ok (x, s)

/-- The translated layer. -/
abbrev layerOf :=
  discard.Discard.Insts.Fictionet_coreLayerTakesASharedASliceU8NoUnitNoUnitNoUnitNoUnitNoUnitNoUnitTuple

/-- The service's state, the log and what crossed: the log is what crossed,
allowed, and the count is the records taken. -/
abbrev Related (s : discard.Discard) (l h : List Crossed) : Prop :=
  l = h ∧ discardRfc.Allowed h ∧ s.discarded.val = min (belows h).length U64.max

theorem forall₂_self {α : Type} (l : List α) : List.Forall₂ (fun x o => x = o) l l := by
  induction l with
  | nil => exact .nil
  | cons a l ih => exact .cons rfl ih

theorem tookBelow_id (done h : List Crossed) :
    tookBelow (Reading.id B U W D) done h = h.flatMap discardRfc.below := by
  induction h generalizing done with
  | nil => rfl
  | cons e h ih =>
    cases e <;> simp only [tookBelow, ih, List.flatMap_cons] <;> rfl

theorem tookAbove_id (done h : List Crossed) :
    tookAbove (Reading.id B U W D) done h = h.flatMap discardRfc.above := by
  induction h generalizing done with
  | nil => rfl
  | cons e h ih =>
    cases e <;> simp only [tookAbove, ih, List.flatMap_cons] <;> rfl

theorem ups_eq (h : List Crossed) : ups h = h.flatMap discardRfc.up := by
  induction h with
  | nil => rfl
  | cons e h ih => cases e <;> simp [discardRfc, ih]

theorem downs_eq (h : List Crossed) : downs h = h.flatMap discardRfc.down := by
  induction h with
  | nil => rfl
  | cons e h ih => cases e <;> simp [discardRfc, ih]

theorem kept {h : List Crossed} (a : discardRfc.Allowed h) :
    Kept discardRfc (Reading.id B U W D) h h where
  allowed := a
  below := (tookBelow_id [] h).symm
  above := (tookAbove_id [] h).symm
  up := by rw [ups_eq]; exact forall₂_self _
  down := by rw [downs_eq]; exact forall₂_self _

/-- Every log can be finished: nothing is owed. -/
theorem recoverable (l : List Crossed) (t : Nat) : discardRfc.Recoverable l t :=
  ⟨[], by simp, by simp [Rfc.From], trivial⟩

theorem onTime (l es : List Crossed) (t t' : Nat) : OnTime discardRfc l es t t' :=
  fun _ => recoverable _ _

theorem at_all (t : Nat) (es : List Crossed) : discardRfc.At t es := by
  intro e _ t' ht
  simp [discardRfc] at ht

/-- Appending items whose answers are each the count before them keeps a
log allowed. -/
theorem allowed_append {h es : List Crossed} (a : discardRfc.Allowed h)
    (hes : ∀ i x, es[i]? = some (Ev.up (Told.answer x)) →
      x.val = min (belows (h ++ es.take i)).length U64.max) :
    discardRfc.Allowed (h ++ es) := by
  intro i x hi
  by_cases lt : i < h.length
  · rw [List.getElem?_append_left lt] at hi
    rw [List.take_append_of_le_length (Nat.le_of_lt lt)]
    exact a i x hi
  · have le : h.length ≤ i := Nat.le_of_not_lt lt
    rw [List.getElem?_append_right le] at hi
    rw [List.take_append, List.take_of_length_le le]
    exact hes _ x hi

theorem allowed_nil : discardRfc.Allowed [] := by
  intro i x hi
  simp at hi

/-- `arrive` throws the record away and counts it. -/
theorem arrive_eq (s : discard.Discard) (now : U64) (b : Slice U8) :
    layerOf.arrive s now b = ok (.Done, ⟨core.num.U64.saturating_add s.discarded 1#u64⟩) := by
  simp [discard.Discard.Insts.Fictionet_coreLayerTakesASharedASliceU8NoUnitNoUnitNoUnitNoUnitNoUnitNoUnitTuple.arrive,
    lift]

/-- The call answers the count and changes nothing. -/
theorem call_eq (s : discard.Discard) (now : U64) (q : discard.Call) :
    discardApi.call s now q = ok (s.discarded, s) := by
  simp [discardApi, discard.Discard.call]

/-- The translated service, from any state `Related` relates, meets the Discard
spec. -/
theorem meets (back : layer.NoUnit → Slice U8 → Prop) (backUp : layer.NoUnit → layer.NoUnit → Prop) :
    MeetsRfc layerOf discardApi discardRfc (Reading.id B U W D) 0 back backUp Related where
  kept := by
    rintro s l h ⟨rfl, a, -⟩
    exact kept a
  arrive := by
    rintro s l h now b ⟨rfl, a, count⟩
    refine ⟨.Done, ⟨core.num.U64.saturating_add s.discarded 1#u64⟩, arrive_eq s now b, trivial,
      Or.inl ⟨[.below b], fun _ => ⟨rfl, ?_, ?_⟩, at_all _ _, onTime _ _ _ _, ?_, ?_⟩⟩
    · refine allowed_append a ?_
      intro i x hi
      cases i <;> simp [answer] at hi
    · simp only [answer, belows_append, belows_cons, asBelow_below, Option.toList_some, belows_nil,
        List.append_nil, List.length_append, List.length_cons, List.length_nil]
      rw [core.num.U64.saturating_add_val_eq]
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
    refine ⟨s.discarded, s, [.above (.call q), .up (.answer s.discarded)], call_eq s now q,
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
    refine ⟨.Nothing, s, [], rfl, ?_, at_all _ _, onTime _ _ _ _, ?_⟩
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
    refine ⟨none, s, [], rfl, ?_, at_all _ _, ?_, ?_⟩
    · simp only [List.append_nil]
      exact ⟨rfl, a, count⟩
    · intro hd hhd
      cases hhd
    · intro _
      exact ⟨onTime _ _ _ _, fun _ => ⟨fun _ _ _ => id, fun _ _ _ _ => trivial⟩⟩
  unblocked := fun hr => ⟨_, unblocked_default layer.NoUnit layer.NoUnit layer.NoUnit _, hr⟩
  wake := by
    intro s l h _
    exact ⟨core.num.U64.MAX, rfl, fun _ t ht => absurd (recoverable l t) ht⟩
  progress := by
    refine ⟨fun _ => 0, fun _ => 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro s l h now s' _ hp
      simp [discard.Discard.Insts.Fictionet_coreLayerTakesASharedASliceU8NoUnitNoUnitNoUnitNoUnitNoUnitNoUnitTuple.pull] at hp
    · intro s l h now s' _ _; exact Nat.le_refl _
    · intro s l h now s' _ _; exact Nat.le_refl _
    · intro s l h now s' s'' w _ _ _ hw hne _
      simp [discard.Discard.Insts.Fictionet_coreLayerLayerNoUnitNoUnitNoUnit.wake] at hw
      subst hw
      exact absurd (by simp [core.num.U64.MAX, U64.max_eq, U64.rMax]) hne
    · intro s l h now hd s' out s'' out' _ hp
      simp [discard.Discard.Insts.Fictionet_coreLayerLayerNoUnitNoUnitNoUnit.prepare] at hp
    · intro s l h now hd s' f s'' _ hp
      simp [discard.Discard.Insts.Fictionet_coreLayerLayerNoUnitNoUnitNoUnit.prepare] at hp

/-- The translated ports of RFC 6335, the trait-impl dictionary a stack
gives the constructor (`Discard::new::<Rfc6335>`). -/
abbrev ports := discard.Rfc6335.Insts.Fictionet_core_examplesDiscardPorts

/-- The start state the constructor builds is related to the empty log. -/
theorem rel_start {port : U16} {s₀ : discard.Discard}
    (start : discard.Discard.new ports port = ok (some s₀)) : Related s₀ [] [] := by
  simp only [discard.Discard.new,
    discard.Rfc6335.Insts.Fictionet_core_examplesDiscardPorts.reserved, bind_ok] at start
  split at start
  · simp at start
  · simp only [Result.ok.injEq, Option.some.injEq] at start
    subst start
    exact ⟨rfl, allowed_nil, by simp⟩

/-- RFC 863's Discard service, translated, meets `discardRfc` from the state
its constructor builds with RFC 6335's ports, on every port the constructor
accepts, for every record, call and time: one hypothesis, the constructor's
answer. -/
theorem discard_meets_rfc (port : U16) (s₀ : discard.Discard)
    (start : discard.Discard.new ports port = ok (some s₀)) :
    ∃ Rel, Rel s₀ [] [] ∧
      MeetsRfc layerOf discardApi discardRfc (Reading.id B U W D) 0
        (fun _ _ => True) (fun _ _ => True) Rel :=
  ⟨Related, rel_start start, meets _ _⟩

/-- The constructor's answer on RFC 863's port, 9. -/
theorem new_port9 : discard.Discard.new ports 9#u16 = ok (some ⟨0#u64⟩) := by
  simp only [discard.Discard.new,
    discard.Rfc6335.Insts.Fictionet_core_examplesDiscardPorts.reserved, bind_ok]
  split
  · rename_i h
    exact absurd h (by decide)
  · rfl

/-- The constructor accepts RFC 863's port, 9. -/
theorem discard_starts_port9 : ∃ s, discard.Discard.new ports 9#u16 = ok (some s) :=
  ⟨_, new_port9⟩

end DiscardExample
