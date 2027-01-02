import IpLayer.Top.Runs.HandsUp
import StackProofs.Top.Glue.PollNativeUnifiedIpCrossed

/-! # What went up inside the host was sent there -/

open Aeneas.Std
open fictionet_layer_ip IpLayerTop StackAccept
open FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace StackGlue.Poll

variable {c₀ : Config} {l : List IpNativeRoutedEv} {was : Turning} {now : Nat}

/-- An event of the log sent the plain packet `f` inside the host at `now`, and nothing else. An ICMP Destination Unreachable is
about a packet that was handed back. -/
def LeftInside (c₀ : Config) (l : List IpNativeRoutedEv) (now : Nat) (f : StackBoundary.Frame) : Prop :=
  ∃ ev taken, .inHost now ev taken ∈ l ∧ ipEvolvedDown c₀ (.normal ev) = [.frame f] ∧
    (Simple4 f.bytes ∨ ∃ n, Simple6 f.bytes n) ∧ UnreachableTold (l.flatMap (ipNativeRoutedAbove c₀)) f.bytes

/-- An event of the log sent the frame inside the host at `now`, and nothing else. -/
private def FrameInside (c₀ : Config) (l : List IpNativeRoutedEv) (now : Nat) (f : StackBoundary.Frame) : Prop :=
  ∃ ev taken, .inHost now ev taken ∈ l ∧ ipEvolvedDown c₀ (.normal ev) = [.frame f]

private theorem one_frame {ev : Whole.Ev} {taken : TakenAddress} {f : StackBoundary.Frame} {rest : List StackBoundary.Frame}
    (whole : (IpNativeRoutedEv.inHost now ev taken).partInside = false)
    (down : ipEvolvedDown c₀ (.normal ev) = (f :: rest).map .frame) : rest = [] := by
  cases ev with
  | send4 _ _ _ _ frames | send6 _ _ frames =>
    obtain rfl := List.map_injective_iff.mpr (fun _ _ => Whole.Down.frame.inj) down
    cases rest <;> first | rfl | cases whole
  | out => exact (List.map_eq_nil_iff.mp (List.cons.inj down).2.symm)
  | _ => cases down

private theorem sends_no_up {ev : Whole.Ev} {u : Whole.Up} {f : StackBoundary.Frame} {rest : List StackBoundary.Frame}
    (down : ipEvolvedDown c₀ (.normal ev) = (f :: rest).map .frame) (up : u ∈ ipEvolvedUp c₀ (.normal ev)) : isUpward u =
        false := by
  cases ev with
  | send4 _ _ _ _ _ out | send6 _ _ _ out =>
    cases out with
    | refused => obtain rfl := List.mem_singleton.mp up; rfl
    | _ => exact (List.not_mem_nil up).elim
  | out => cases up
  | _ => cases down

/-- **What an event inside the host handed up, an event before it sent there**, at the same time and with the same octets. -/
theorem Crossed.left_of_up (crossed : Crossed c₀ l was) {ev : Whole.Ev} {taken : TakenAddress} {u : Whole.Up}
    (there : .inHost now ev taken ∈ l) (up : u ∈ ipEvolvedUp c₀ (.normal ev)) (upward : isUpward u = true) :
    ∃ f, LeftInside c₀ l now f ∧ ipEvolvedBelow c₀ (.normal ev) = [arrivalOf f] := by
  suffices all : (∀ now k, was ≠ .part now k) ∧ (∀ now f rest, was = .sent now f rest → rest = [] ∧ FrameInside c₀ l now f) ∧
      ∀ now ev taken, .inHost now ev taken ∈ l → ∀ u ∈ ipEvolvedUp c₀ (.normal ev), isUpward u = true →
        ∃ f, FrameInside c₀ l now f ∧ ipEvolvedBelow c₀ (.normal ev) = [arrivalOf f] from
    have ⟨f, ⟨ev, taken, there, down⟩, same⟩ := all.2.2 now ev taken there u up upward
    ⟨f, ⟨ev, taken, there, down, crossed.sends _ there _ _ _ _ rfl down⟩, same⟩
  clear there up upward
  obtain ⟨turned, -, -, whole, -⟩ := crossed
  induction turned with
  | nil none_ => subst none_; exact ⟨nofun, nofun, fun _ _ _ there => (List.not_mem_nil there).elim⟩
  | @snoc log _ _ e _ turn ih =>
    obtain ⟨part, sent, ups⟩ := ih fun e there => whole e (List.mem_append_left _ there)
    have last := whole e (by simp)
    have rows (new : ∀ now ev taken, e = .inHost now ev taken → ∀ u ∈ ipEvolvedUp c₀ (.normal ev), isUpward u = true →
        ∃ f, FrameInside c₀ log now f ∧ ipEvolvedBelow c₀ (.normal ev) = [arrivalOf f]) :
        ∀ now ev taken, .inHost now ev taken ∈ log ++ [e] → ∀ u ∈ ipEvolvedUp c₀ (.normal ev), isUpward u = true →
          ∃ f, FrameInside c₀ (log ++ [e]) now f ∧ ipEvolvedBelow c₀ (.normal ev) = [arrivalOf f] :=
      fun now ev taken there u up upward =>
        have ⟨f, left, same⟩ := (List.mem_append.mp there).elim (ups now ev taken · u up upward)
          fun is => new now ev taken (List.mem_singleton.mp is).symm u up upward
        ⟨f, left.imp fun _ => .imp fun _ => .imp_left (List.mem_append_left _), same⟩
    cases turn with
    | other _ link => exact ⟨nofun, nofun, rows fun _ _ _ is => (link _ _ _ is).elim⟩
    | refused _ no =>
      refine ⟨nofun, nofun, rows fun _ _ _ is u up upward => ?_⟩
      cases is; rw [no, List.mem_singleton] at up; subst up; cases upward
    | sent _ went =>
      obtain rfl := one_frame last went
      refine ⟨nofun, fun _ _ _ is => ?_, rows fun _ _ _ is u up upward => ?_⟩
      · cases is; exact ⟨rfl, _, _, List.mem_append_right _ (List.mem_singleton_self _), went⟩
      · cases is; cases upward.symm.trans (sends_no_up went up)
    | arrives same =>
      refine ⟨fun _ _ is => ?_, fun _ _ _ is => ?_, rows fun _ _ _ is _ _ _ => ?_⟩
      · unfold arrivedBy at is
        split at is <;> first | exact by cases last | exact by cases is
      · unfold arrivedBy at is
        split at is <;> cases is
      · cases is; exact ⟨_, (sent _ _ _ rfl).2, same⟩
    | arrivesFirst => cases (sent _ _ _ rfl).1
    | completed => exact (part _ _ rfl).elim
    | @handedBack _ _ back _ _ same =>
      refine ⟨nofun, nofun, rows fun _ _ _ is u up upward => ?_⟩
      cases is
      cases back with
      | handBack4 | handBack6 => cases up
      | refused lost => cases lost <;> cases same; cases up
      | _ => cases same

end StackGlue.Poll
