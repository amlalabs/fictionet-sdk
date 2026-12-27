module
public import FictionetCore
import all FictionetCore.Groups.layer_Chain_Insts_Fictionet_coreLayerTakes_pull
import all FictionetCore.Groups.layer_pull_through
import all FictionetCore.Groups.layer_pulled_up
import CoreProofs.Lemmas.Counted
public section

/-! # Effect of a chain's `pull`

`PullRun`: every run of `Chain::pull`. The only proofs that unfold it,
`pull_through` and `pulled_up`. -/

open Aeneas Aeneas.Std Result
open fictionet_core

namespace Machines
namespace Calls

variable {L U Bl Ab Ab' Rq Rq' Rd Rf Ur Ur' N KL KU Lesson : Type}
  {up : layer.Takes U Ab Ab' Ur Ur' Rq' Rq N KU} {lo : layer.Takes L Bl Ab Rf Ur Rq Rd N KL}
  {tells : layer.Told L Lesson} {learns : layer.Learns U Lesson}

/-- What a chain hands up when its upper layer answered `a` to a record pulled
from the lower. -/
@[expose] def pullAnswer : layer.Arrival Ab' Ur → layer.Pulled Ab'
  | .Up above => .Up above
  | _ => .Taken

/-- After the upper layer's answer: a held unit is let go, a refusal goes to
the lower layer. -/
@[expose] def PullSettled (up : layer.Takes U Ab Ab' Ur Ur' Rq' Rq N KU)
    (lo : layer.Takes L Bl Ab Rf Ur Rq Rd N KL) (now : U64) (l : L) (u : U) :
    layer.Arrival Ab' Ur → L → U → Prop
  | .Held, l', u' => l' = l ∧ up.HoldsInst.release u now none = ok u'
  | .Refused why, l', u' => lo.refused l now why = ok l' ∧ u' = u
  | _, l', u' => l' = l ∧ u' = u

/-- The upper layer hears of the lower layer's failed resolution, if any. -/
@[expose] def PullFailed (up : layer.Takes U Ab Ab' Ur Ur' Rq' Rq N KU) (now : U64) (u : U) :
    Option U128 → U → Prop
  | none, u' => u' = u
  | some hop, u' => up.LayerInst.failed_v6 u now hop = ok u'

/-- The runs of a chain's `pull`. -/
inductive PullRun (up : layer.Takes U Ab Ab' Ur Ur' Rq' Rq N KU) (lo : layer.Takes L Bl Ab Rf Ur Rq Rd N KL)
    (tells : layer.Told L Lesson) (learns : layer.Learns U Lesson)
    (s : layer.Chain L U Rq' Rq N) (now : U64) :
    layer.Pulled Ab' → layer.Chain L U Rq' Rq N → Prop
  /-- The lower layer owes nothing: the upper layer's own. -/
  | upper {p : layer.Pulled Ab'} {l : L} {u : U} (lower : lo.pull s.lower now = ok (.Nothing, l))
      (upper : up.pull s.upper now = ok (p, u)) :
      PullRun up lo tells learns s now p { s with lower := l, upper := u }
  /-- The lower layer took a step; the upper one hears of a failed
  resolution and may send again. -/
  | step {l l₂ : L} {failed : Option U128} {u u₂ : U}
      (lower : lo.pull s.lower now = ok (.Taken, l))
      (read : lo.LayerInst.take_failed_v6 l = ok (failed, l₂))
      (report : PullFailed up now s.upper failed u)
      (unblocked : up.LayerInst.unblocked u = ok u₂) :
      PullRun up lo tells learns s now .Taken { s with lower := l₂, upper := u₂ }
  /-- The lower layer hands a record up; the upper layer's lesson goes down. -/
  | up {x : Ab} {a : layer.Arrival Ab' Ur} {l l₂ l₃ : L} {u u₂ u₃ : U}
      (lower : lo.pull s.lower now = ok (.Up x, l))
      (upper : up.arrive s.upper now x = ok (a, u))
      (settled : PullSettled up lo now l u a l₂ u₂)
      (taught : layer.teach learns tells l₂ u₂ now = ok (l₃, u₃)) :
      PullRun up lo tells learns s now (pullAnswer a) { s with lower := l₃, upper := u₃ }

/-- A chain's `pull` answers its runs. -/
theorem chain_pull_effect {s s' : layer.Chain L U Rq' Rq N} {now : U64} {answer : layer.Pulled Ab'} :
    (layer.Chain.Insts.Fictionet_coreLayerTakes up up.LayerInst lo tells learns).pull s now =
        ok (answer, s') ↔ PullRun up lo tells learns s now answer s' := by
  constructor
  · intro run
    simp only [layer.Chain.Insts.Fictionet_coreLayerTakes.pull, layer.pull_through] at run
    obtain ⟨⟨a₀, l₀, u₀⟩, through, run⟩ := Counted.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    cases Result.ok_injective run
    obtain ⟨⟨p, l⟩, lower, through⟩ := Counted.bind_ok_inv through
    cases p with
    | Nothing =>
      simp only [uncurry_apply_pair] at through
      obtain ⟨⟨p, u⟩, upper, through⟩ := Counted.bind_ok_inv through
      cases Result.ok_injective through
      exact .upper lower upper
    | Taken =>
      simp only [uncurry_apply_pair] at through
      obtain ⟨⟨failed, l₂⟩, read, through⟩ := Counted.bind_ok_inv through
      simp only [uncurry_apply_pair] at through
      obtain ⟨u, report, through⟩ := Counted.bind_ok_inv through
      obtain ⟨u₂, unblocked, through⟩ := Counted.bind_ok_inv through
      cases Result.ok_injective through
      cases failed with
      | none => exact .step lower read (Result.ok_injective report).symm unblocked
      | some hop => exact .step lower read report unblocked
    | Up x =>
      simp only [uncurry_apply_pair, layer.pulled_up] at through
      obtain ⟨⟨a, u⟩, upper, through⟩ := Counted.bind_ok_inv through
      simp only [uncurry_apply_pair] at through
      obtain ⟨⟨l₂, u₂, a'⟩, settled, through⟩ := Counted.bind_ok_inv through
      simp only [uncurry_apply_pair] at through
      obtain ⟨⟨l₃, u₃⟩, taught, through⟩ := Counted.bind_ok_inv through
      cases Result.ok_injective through
      cases a with
      | Refused why =>
        obtain ⟨l₄, refused, settled⟩ := Counted.bind_ok_inv settled
        cases Result.ok_injective settled
        exact .up lower upper ⟨refused, rfl⟩ taught
      | Held =>
        obtain ⟨u₄, released, settled⟩ := Counted.bind_ok_inv settled
        cases Result.ok_injective settled
        exact .up lower upper ⟨rfl, released⟩ taught
      | _ =>
        cases Result.ok_injective settled
        exact .up lower upper ⟨rfl, rfl⟩ taught
  · intro run
    simp only [layer.Chain.Insts.Fictionet_coreLayerTakes.pull, layer.pull_through]
    cases run with
    | upper lower upper => simp [lower, upper]
    | @step l l₂ failed u u₂ lower read report unblocked =>
      cases failed with
      | none => cases report; simp [lower, read, unblocked]
      | some hop =>
        have report : up.LayerInst.failed_v6 s.upper now hop = ok u := report
        simp [lower, read, report, unblocked]
    | @up x a l l₂ l₃ u u₂ u₃ lower upper settled taught =>
      cases a <;> obtain ⟨left, right⟩ := settled
      case Refused why => subst right; simp [layer.pulled_up, lower, upper, left, taught, pullAnswer]
      case Held => subst left; simp [layer.pulled_up, lower, upper, right, taught, pullAnswer]
      all_goals subst left right; simp [layer.pulled_up, lower, upper, taught, pullAnswer]

/-- A chain that owes nothing up has two layers that owe nothing. -/
theorem chain_pull_nothing {s s' : layer.Chain L U Rq' Rq N} {now : U64}
    (run : (layer.Chain.Insts.Fictionet_coreLayerTakes up up.LayerInst lo tells learns).pull s now =
      ok (.Nothing, s')) :
    lo.pull s.lower now = ok (.Nothing, s'.lower) ∧ up.pull s.upper now = ok (.Nothing, s'.upper) := by
  have run := chain_pull_effect.1 run
  generalize shown : layer.Pulled.Nothing = answer at run
  cases run with
  | upper lower upper => subst shown; exact ⟨lower, upper⟩
  | step => cases shown
  | @up x a => cases a <;> cases shown

/-- A chain hands up its upper layer's own record, or the one it answered to a
record of the lower layer. -/
theorem chain_pull_up {s s' : layer.Chain L U Rq' Rq N} {now : U64} {y : Ab'}
    (run : (layer.Chain.Insts.Fictionet_coreLayerTakes up up.LayerInst lo tells learns).pull s now =
      ok (.Up y, s')) :
    (∃ l u, lo.pull s.lower now = ok (.Nothing, l) ∧ up.pull s.upper now = ok (.Up y, u) ∧
      s' = { s with lower := l, upper := u }) ∨
    ∃ x l u l' u', lo.pull s.lower now = ok (.Up x, l) ∧ up.arrive s.upper now x = ok (.Up y, u) ∧
      layer.teach learns tells l u now = ok (l', u') ∧ s' = { s with lower := l', upper := u' } := by
  have run := chain_pull_effect.1 run
  generalize shown : layer.Pulled.Up y = answer at run
  cases run with
  | upper lower upper => subst shown; exact .inl ⟨_, _, lower, upper, rfl⟩
  | step => cases shown
  | @up x a l l₂ l₃ u u₂ u₃ lower upper settled taught =>
    cases a <;> simp only [pullAnswer, layer.Pulled.Up.injEq, reduceCtorEq] at shown
    subst shown
    obtain ⟨rfl, rfl⟩ := settled
    exact .inr ⟨x, _, _, l₃, u₃, lower, upper, taught, rfl⟩

end Calls
end Machines
