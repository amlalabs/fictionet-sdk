import IpLayer.Top.Runs.SentWithin
import StackProofs.Acceptance.DatagramSizes
import StackProofs.Top.Accept.RecordsOf
import StackProofs.Top.Accept.SettingsKept
import StackProofs.Top.Control.AnsweredLog
import StackProofs.Top.Control.NamesMost
import StackProofs.Top.Control.PublicRecord

/-! # `InOnePiece` at every reached state

Every datagram that IP hands on, on the link or inside the host, is one packet, no longer than its way takes. -/

open Aeneas.Std
open IpLayerHost IpLayerTop
open FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open StackGlue.Poll StackAccept

set_option autoImplicit false

namespace StackAcceptJoin

variable {s : Settings} {st st' : IpEvolvedState} {e : IpNativeRoutedEv} {req : Send} {frames : List StackBoundary.Frame}

private theorem one_whole (order : e.partInside = false) (inside : ∀ more f g, frames = f :: g :: more → e.partInside = true) :
    frames.length ≤ 1 := by
  rcases frames with _ | ⟨f, _ | ⟨g, more⟩⟩
  · simp
  · simp
  · cases order.symm.trans (inside more f g rfl)

/-- A step in order hands on at most one packet of a SEND of UDP, and the way takes it. -/
theorem sent_in_one (step : IpNativeRoutedStep s.ip st e st') (order : Orderly s.ip st e)
    (sends : udpFrames e = some (req, frames)) :
    frames.length ≤ 1 ∧ ∀ f ∈ frames, f.bytes.length ≤ takes s st e (sendKey req) := by
  unfold udpFrames at sends
  split at sends
  · rename_i is_
    split at sends <;> cases sends
    cases e with
    | evolved e =>
      cases e with
      | normal | routed | taken => cases is_; cases order.path
      | routedWrap4 =>
        cases is_
        obtain ⟨f, rfl, four, within⟩ := step.sent4_within
        refine ⟨le_rfl, fun _ inside => ?_⟩
        cases List.mem_singleton.mp inside
        exact within.trans_eq (pathTakes4 (path := sendKey req) four).symm
      | routedWrap6 => obtain ⟨_, _, _, _, same, -⟩ := step.1; subst same; cases is_
      | configuredReconfig6 =>
        obtain ⟨-, -, -, -, ⟨_, report, -⟩ | ⟨_, report, -⟩⟩ := step.1 <;> (subst report; cases is_)
      | _ => cases is_
    | inHost =>
      cases is_
      refine ⟨one_whole order.whole (by rintro _ _ _ rfl; rfl), fun f inside => ?_⟩
      obtain ⟨four, within⟩ := step.inside4_within inside
      simpa [takes, insideOnly, hostTakes, sendKey, four] using within
    | _ => cases is_
  · rename_i is_
    split at sends <;> cases sends
    cases e with
    | evolved e =>
      cases e with
      | normal | routed | taken => cases is_; cases order.path
      | routedWrap4 => obtain ⟨_, _, _, _, _, _, _, same, -⟩ := step.1; subst same; cases is_
      | routedWrap6 =>
        cases is_
        obtain ⟨f, rfl, six, within⟩ := step.sent6_within
        refine ⟨le_rfl, fun _ inside => ?_⟩
        cases List.mem_singleton.mp inside
        simpa [takes, insideOnly, pathTakes, sendKey, six] using And.intro within (order.within6 req f rfl)
      | configuredReconfig6 =>
        obtain ⟨-, -, -, -, ⟨_, report, -⟩ | ⟨_, report, -⟩⟩ := step.1 <;> (subst report; cases is_)
      | _ => cases is_
    | inHost =>
      cases is_
      refine ⟨one_whole order.whole (by rintro _ _ _ rfl; rfl), fun f inside => ?_⟩
      obtain ⟨six, within⟩ := step.inside6_within inside
      simpa [takes, insideOnly, hostTakes, sendKey, six] using within
    | _ => cases is_
  · cases sends

variable {p : PublicProfile} {state : p.State} {m : PublicModel p} {n : Nat} {r : Records}

/-- The state of IP before the event `i` of its record, where that event is a step in order. -/
theorem ip_before (reached : PublicReached p state m) (records : RecordsOf n m r) (holds : HoldsSettings s m) {i : Nat}
    (at_ : r.ipLog[i]? = some e) :
    ∃ st st', ControlRun s.ip (ipStart s) (r.ipLog.take i) st ∧ IpNativeRoutedStep s.ip st e st' ∧ Orderly s.ip st e := by
  obtain ⟨_, run⟩ := reached.controlled
  rw [records.ipLog] at at_ ⊢
  obtain ⟨short, rfl⟩ := List.getElem?_eq_some_iff.mp at_
  obtain ⟨st, st', before, step, accounted⟩ := run.split
    ((List.take_append_drop i m.ipLog).symm.trans (by rw [List.drop_eq_getElem_cons short]))
  exact ⟨st, st', holds.control before.control, holds.ip ▸ step, holds.ip ▸ accounted.2.2.2.2.2⟩

/-- **A datagram of UDP goes in one packet, which its destination takes.** -/
theorem in_one_piece (reached : PublicReached p state m) (records : RecordsOf n m r)
    (holds : HoldsSettings s m) : InOnePiece s r := by
  intro i e req frames at_ sends _
  obtain ⟨st, _, before, step, order⟩ := ip_before reached records holds at_
  have ⟨one, within⟩ := sent_in_one step order sends
  exact ⟨one, st, before, within⟩

#print axioms in_one_piece

end StackAcceptJoin
