import StackProofs.Top.Glue.PollNativeReasmSweep
import IpLayer.Top.Rfc.RunsLatestKept

/-! What the expiry before a fragment adds to the log of the native IP relations: silent events at
one time. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_layer_ip
open IpLayerTop
open FictionetSpec.Ip.Host
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory}

/-- The event shows nothing at the layer boundaries and happens at `t`. -/
def _root_.IpLayerTop.IpEvolvedEv.SilentAt (c₀ : Config) (t : Nat) (ev : IpEvolvedEv) : Prop :=
  ipEvolvedBelow c₀ ev = [] ∧ ipEvolvedAbove c₀ ev = [] ∧
    ipEvolvedUp c₀ ev = [] ∧ ipEvolvedDown c₀ ev = [] ∧ ipEvolvedTime c₀ ev = some t

private theorem latest_of_all {E B U W D : Type} {r : Machines.Rfc E B U W D} {t : Nat} :
    ∀ es : List E, (∀ e ∈ es, r.time e = some t) → es ≠ [] → r.latest es = t
  | [], _, no => absurd rfl no
  | [e], all, _ => by simp [Machines.Rfc.latest, all e List.mem_cons_self]
  | e :: e' :: es, all, _ => by
    have rest := latest_of_all (e' :: es) (fun x member => all x (List.mem_cons_of_mem _ member)) (by simp)
    rw [Machines.Rfc.latest, rest, all e List.mem_cons_self]; simp

/-- The ends leave what the log keeps as it was, and bring its clock to their time. -/
theorem SilentRun.log {step : IpEvolvedState → IpEvolvedEv → IpEvolvedState → Prop} {c₀ : Config}
    {t : Nat} {s s1 : StackDriven.IpState im} {st : IpEvolvedState} {q0 : Whole.State} {pre : List IpEvolvedEv}
    (ends : SilentRun step (·.SilentAt c₀ t) t s st s1 q0 pre)
    {r : Machines.Rfc IpEvolvedEv Whole.Below Whole.Up Whole.FromTransport Whole.Down}
    (below : r.below = ipEvolvedBelow c₀) (above : r.above = ipEvolvedAbove c₀)
    (up : r.up = ipEvolvedUp c₀) (down : r.down = ipEvolvedDown c₀) (time : r.time = ipEvolvedTime c₀)
    {l : List IpEvolvedEv} {h : List IpEv} (allowed : r.Allowed (l ++ pre))
    (kept : Kept r RfcFormIpReading.ipReading l h) (le : r.latest l ≤ t) :
    Kept r RfcFormIpReading.ipReading (l ++ pre) h ∧ r.At t pre ∧ (pre ≠ [] → r.latest (l ++ pre) = t) := by
  have timed : ∀ ev ∈ pre, r.time ev = some t := fun ev member => by
    rw [time]; exact (ends.quiet ev member).2.2.2.2
  refine ⟨⟨allowed, ?_, ?_, ?_, ?_⟩, fun ev member at_ some_ => ?_, fun some_ => ?_⟩
  · rw [List.flatMap_append, below, List.flatMap_eq_nil_iff.mpr fun ev member => (ends.quiet ev member).1,
      List.append_nil, ← below]
    exact kept.below
  · rw [List.flatMap_append, above, List.flatMap_eq_nil_iff.mpr fun ev member => (ends.quiet ev member).2.1,
      List.append_nil, ← above]
    exact kept.above
  · unfold Machines.Rfc.madeUp
    rw [List.flatMap_append, up, List.flatMap_eq_nil_iff.mpr fun ev member => (ends.quiet ev member).2.2.1,
      List.append_nil, ← up]
    exact kept.up
  · unfold Machines.Rfc.madeDown
    rw [List.flatMap_append, down, List.flatMap_eq_nil_iff.mpr fun ev member => (ends.quiet ev member).2.2.2.1,
      List.append_nil, ← down]
    exact kept.down
  · rw [timed ev member] at some_; exact (Option.some.inj some_).symm
  · rw [IpLayerTop.latest_append, latest_of_all pre timed some_]; exact Nat.max_eq_right le

end StackGlue.Poll
