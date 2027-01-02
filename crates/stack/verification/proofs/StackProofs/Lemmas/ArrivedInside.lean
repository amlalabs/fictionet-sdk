import StackProofs.Acceptance.Inside

/-! # What arrives inside the host was sent there

By `TurnedBack` a frame that an event inside the host takes in is one that an event inside the host sent, octet for octet. -/

open IpLayerTop
open FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackAccept

variable {c₀ : fictionet_layer_ip.Config} {log : List IpNativeRoutedEv}

/-- An event of the log sent the frame inside the host. -/
private def SentThere (c₀ : fictionet_layer_ip.Config) (log : List IpNativeRoutedEv) (f : StackBoundary.Frame) : Prop :=
  ∃ now ev taken, .inHost now ev taken ∈ log ∧ .frame f ∈ ipEvolvedDown c₀ (.normal ev)

/-- A send that is refused takes nothing in. -/
private theorem refused_takes_none {ev : Whole.Ev} {why} (no : ipEvolvedUp c₀ (.normal ev) = [.refused why])
    (still : ipEvolvedDown c₀ (.normal ev) = []) : ipEvolvedBelow c₀ (.normal ev) = [] := by
  cases ev with
  | recv4 _ _ up | recv6 _ _ up | icmp4 _ _ _ up | icmp6 _ _ _ up => cases up <;> cases no
  | send4Unsent | send6Unsent => cases still
  | _ => first | rfl | cases no

/-- **A frame that arrives inside the host was sent there.** -/
theorem TurnedBack.sent_of_came (turned : TurnedBack c₀ log) {now : Nat} {ev : Whole.Ev} {taken : TakenAddress} {b : Whole.Below}
    (there : .inHost now ev taken ∈ log) (came : b ∈ ipEvolvedBelow c₀ (.normal ev)) :
    ∃ now ev taken f, .inHost now ev taken ∈ log ∧ .frame f ∈ ipEvolvedDown c₀ (.normal ev) ∧ b = arrivalOf f := by
  obtain ⟨last, runs, -⟩ := turned
  suffices all : (∀ now f rest, last = .sent now f rest → ∀ x ∈ f :: rest, SentThere c₀ log x) ∧
      ∀ now ev taken, .inHost now ev taken ∈ log → ∀ b ∈ ipEvolvedBelow c₀ (.normal ev), ∃ f, SentThere c₀ log f ∧ b = arrivalOf
          f by
    obtain ⟨f, ⟨now, ev, taken, sent⟩, is⟩ := all.2 now ev taken there b came
    exact ⟨now, ev, taken, f, sent.1, sent.2, is⟩
  clear there came
  induction runs with
  | nil none_ => subst none_; exact ⟨(fun _ _ _ is => nomatch is), fun _ _ _ there => nomatch there⟩
  | @snoc log _ _ e _ turn ih =>
    obtain ⟨waits, arrived⟩ := ih
    have more {f} : SentThere c₀ log f → SentThere c₀ (log ++ [e]) f := fun ⟨now, ev, taken, there, down⟩ =>
      ⟨now, ev, taken, List.mem_append_left _ there, down⟩
    have rows (new : ∀ now ev taken, e = .inHost now ev taken → ∀ b ∈ ipEvolvedBelow c₀ (.normal ev), ∃ f, SentThere c₀ log f ∧ b =
        arrivalOf f) :
        ∀ now ev taken, .inHost now ev taken ∈ log ++ [e] → ∀ b ∈ ipEvolvedBelow c₀ (.normal ev),
          ∃ f, SentThere c₀ (log ++ [e]) f ∧ b = arrivalOf f := fun now ev taken there b came =>
      have ⟨f, sent, is⟩ := (List.mem_append.mp there).elim (arrived now ev taken · b came)
        fun last => new now ev taken (List.mem_singleton.mp last).symm b came
      ⟨f, more sent, is⟩
    have idle {ev : Whole.Ev} (none_ : ipEvolvedBelow c₀ (.normal ev) = []) (b : Whole.Below) :
        b ∈ ipEvolvedBelow c₀ (.normal ev) → ∃ f, SentThere c₀ log f ∧ b = arrivalOf f := by rw [none_]; nofun
    cases turn with
    | other _ link => exact ⟨nofun, rows fun _ _ _ is => (link _ _ _ is).elim⟩
    | @refused _ _ ev _ _ _ no still =>
      refine ⟨nofun, rows fun _ _ _ is => ?_⟩
      cases is
      exact idle (refused_takes_none no still)
    | @sent _ _ ev _ _ _ _ went =>
      refine ⟨fun _ _ _ is x among => ?_, rows fun _ _ _ is => ?_⟩
      · cases is
        exact ⟨_, _, _, List.mem_append_right _ (List.mem_singleton_self _), went ▸ List.mem_map_of_mem among⟩
      · cases is
        exact idle (by cases ev <;> first | rfl | cases went)
    | arrives same =>
      refine ⟨fun _ _ _ is => ?_, rows fun _ _ _ is b came => ?_⟩
      · unfold arrivedBy at is
        split at is <;> cases is
      · cases is
        exact ⟨_, waits _ _ _ rfl _ List.mem_cons_self, List.mem_singleton.mp (same ▸ came)⟩
    | arrivesFirst same =>
      refine ⟨fun _ _ _ is x among => ?_, rows fun _ _ _ is b came => ?_⟩
      · cases is
        exact more (waits _ _ _ rfl _ (List.mem_cons_of_mem _ among))
      · cases is
        exact ⟨_, waits _ _ _ rfl _ List.mem_cons_self, List.mem_singleton.mp (same ▸ came)⟩
    | @completed _ _ ev _ done =>
      refine ⟨fun _ _ _ is => ?_, rows fun _ _ _ is => ?_⟩
      · unfold arrivedBy at is
        split at is <;> cases is
      · cases is
        exact idle (by cases ev <;> first | rfl | cases done)
    | @handedBack _ _ ev _ _ same =>
      refine ⟨nofun, rows fun _ _ _ is => ?_⟩
      cases is
      exact idle (by
        cases ev with
        | refused lost => cases lost <;> first | rfl | cases same
        | _ => first | rfl | cases same)

#print axioms TurnedBack.sent_of_came

end StackAccept
