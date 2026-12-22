module
public import FictionetCore
import all FictionetCore.Groups.layer_Chain_Insts_Fictionet_coreLayerTakes_arrive
import all FictionetCore.Groups.layer_arrive_through
import all FictionetCore.Groups.layer_up_through
import CoreProofs.Lemmas.Counted
public section

/-! # Effect of a chain's `arrive`

`ArriveRun`: every run of `Chain::arrive`. The only proofs that unfold it,
`arrive_through` and `up_through`. -/

open Aeneas Aeneas.Std Result
open fictionet_core

namespace Machines
namespace Calls

variable {L U Bl Ab Ab' Rq Rq' Rd Rf Ur Ur' N KL KU Lesson : Type}
  {up : layer.Takes U Ab Ab' Ur Ur' Rq' Rq N KU} {lo : layer.Takes L Bl Ab Rf Ur Rq Rd N KL}
  {tells : layer.Told L Lesson} {learns : layer.Learns U Lesson}

/-- What a chain answers when its upper layer answered `a`: a refusal went to
the lower layer. -/
@[expose] def arriveAnswer : layer.Arrival Ab' Ur → layer.Arrival Ab' Rf
  | .Done => .Done
  | .Up above => .Up above
  | .Held => .Held
  | .Refused _ => .Done

/-- The lower layer hears the upper layer's refusal and nothing else. -/
@[expose] def ArriveSettled (lo : layer.Takes L Bl Ab Rf Ur Rq Rd N KL) (now : U64) (l : L) :
    layer.Arrival Ab' Ur → L → Prop
  | .Refused why, next => lo.refused l now why = ok next
  | _, next => next = l

/-- The runs of a chain's `arrive`. -/
inductive ArriveRun (up : layer.Takes U Ab Ab' Ur Ur' Rq' Rq N KU) (lo : layer.Takes L Bl Ab Rf Ur Rq Rd N KL)
    (tells : layer.Told L Lesson) (learns : layer.Learns U Lesson)
    (s : layer.Chain L U Rq' Rq N) (now : U64) (b : Bl) :
    layer.Arrival Ab' Rf → layer.Chain L U Rq' Rq N → Prop
  /-- The lower layer keeps the record; the upper layer may send again. -/
  | done {l : L} {u : U} (lower : lo.arrive s.lower now b = ok (.Done, l))
      (unblocked : up.LayerInst.unblocked s.upper = ok u) :
      ArriveRun up lo tells learns s now b .Done { s with lower := l, upper := u }
  /-- The lower layer refuses the record. -/
  | refused {why : Rf} {l : L} (lower : lo.arrive s.lower now b = ok (.Refused why, l)) :
      ArriveRun up lo tells learns s now b (.Refused why) { s with lower := l }
  /-- The lower layer holds a record for the upper one. -/
  | held {l l' : L} {u : U} (lower : lo.arrive s.lower now b = ok (.Held, l))
      (through : layer.held_through lo tells up learns l s.upper now = ok (l', u)) :
      ArriveRun up lo tells learns s now b .Done { s with lower := l', upper := u }
  /-- The lower layer hands a record up; the upper layer's lesson goes down. -/
  | up {x : Ab} {a : layer.Arrival Ab' Ur} {l l₂ l₃ : L} {u u₂ : U}
      (lower : lo.arrive s.lower now b = ok (.Up x, l))
      (upper : up.arrive s.upper now x = ok (a, u))
      (settled : ArriveSettled lo now l a l₂)
      (taught : layer.teach learns tells l₂ u now = ok (l₃, u₂)) :
      ArriveRun up lo tells learns s now b (arriveAnswer a) { s with lower := l₃, upper := u₂ }

/-- A chain's `arrive` answers its runs. -/
theorem chain_arrive_effect {s s' : layer.Chain L U Rq' Rq N} {now : U64} {b : Bl}
    {answer : layer.Arrival Ab' Rf} :
    (layer.Chain.Insts.Fictionet_coreLayerTakes up up.LayerInst lo tells learns).arrive s now b =
        ok (answer, s') ↔ ArriveRun up lo tells learns s now b answer s' := by
  constructor
  · intro run
    simp only [layer.Chain.Insts.Fictionet_coreLayerTakes.arrive, layer.arrive_through] at run
    obtain ⟨⟨a₀, l₀, u₀⟩, through, run⟩ := Counted.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    cases Result.ok_injective run
    obtain ⟨⟨a, l⟩, lower, through⟩ := Counted.bind_ok_inv through
    cases a with
    | Done =>
      simp only [uncurry_apply_pair] at through
      obtain ⟨u, unblocked, through⟩ := Counted.bind_ok_inv through
      cases Result.ok_injective through
      exact .done lower unblocked
    | Refused why =>
      simp only [uncurry_apply_pair] at through
      cases Result.ok_injective through
      exact .refused lower
    | Held =>
      simp only [uncurry_apply_pair] at through
      obtain ⟨⟨l', u⟩, held, through⟩ := Counted.bind_ok_inv through
      cases Result.ok_injective through
      exact .held lower held
    | Up x =>
      simp only [uncurry_apply_pair, layer.up_through] at through
      obtain ⟨⟨a, u⟩, upper, through⟩ := Counted.bind_ok_inv through
      simp only [uncurry_apply_pair] at through
      obtain ⟨⟨l₂, a'⟩, settled, through⟩ := Counted.bind_ok_inv through
      simp only [uncurry_apply_pair] at through
      obtain ⟨⟨l₃, u₂⟩, taught, through⟩ := Counted.bind_ok_inv through
      cases Result.ok_injective through
      cases a with
      | Refused why =>
        obtain ⟨l₄, refused, settled⟩ := Counted.bind_ok_inv settled
        cases Result.ok_injective settled
        exact .up lower upper refused taught
      | _ =>
        cases Result.ok_injective settled
        exact .up lower upper rfl taught
  · intro run
    simp only [layer.Chain.Insts.Fictionet_coreLayerTakes.arrive, layer.arrive_through]
    cases run with
    | done lower unblocked => simp [lower, unblocked]
    | refused lower => simp [lower]
    | held lower through => simp [lower, through]
    | @up x a l l₂ l₃ u u₂ lower upper settled taught =>
      cases a with
      | Refused why =>
        have refused : lo.refused l now why = ok l₂ := settled
        simp [layer.up_through, lower, upper, refused, taught, arriveAnswer]
      | _ =>
        cases settled
        simp [layer.up_through, lower, upper, taught, arriveAnswer]

/-- A chain hands up a record of its upper layer, which took one of the lower's. -/
theorem chain_arrive_up {s s' : layer.Chain L U Rq' Rq N} {now : U64} {b : Bl} {y : Ab'}
    (run : (layer.Chain.Insts.Fictionet_coreLayerTakes up up.LayerInst lo tells learns).arrive s now b =
      ok (.Up y, s')) :
    ∃ x l u l' u', lo.arrive s.lower now b = ok (.Up x, l) ∧ up.arrive s.upper now x = ok (.Up y, u) ∧
      layer.teach learns tells l u now = ok (l', u') ∧ s' = { s with lower := l', upper := u' } := by
  have run := chain_arrive_effect.1 run
  generalize shown : layer.Arrival.Up y = answer at run
  cases run with
  | @up x a l l₂ l₃ u u₂ lower upper settled taught =>
    cases a <;> simp only [arriveAnswer, layer.Arrival.Up.injEq, reduceCtorEq] at shown
    subst shown
    cases settled
    exact ⟨x, _, u, l₃, u₂, lower, upper, taught, rfl⟩
  | _ => cases shown

end Calls
end Machines
