import IpLayer.Top.Routes.SameRows
import IpLayer.Top.Runs.Hops4
import StackProofs.Top.Control.Judged6

/-! # The next hops of owed IPv4 messages, over events that are accounted for

An event that is accounted for chooses the hop of the message it makes and leaves the others, or it is a Redirect, and then a
message may go by that. So `Hops4` holds after it. -/

open Aeneas.Std
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open fictionet_layer_ip IpLayerHost IpLayerTop StackAccept

set_option autoImplicit false

namespace StackGlue.Poll

variable {c₀ : Config} {log es : List IpNativeRoutedEv} {st st' : IpEvolvedState} {e : IpNativeRoutedEv} {ev : Whole.Ev}
  {but : List UInt8 → Prop}

/-- An IPv4 message that the event makes inside the host is of `but`. -/
def Exempt (but : List UInt8 → Prop) (e : IpNativeRoutedEv) : Prop :=
  insideOnly e = true → ∀ ev, wholeEvent e = some ev → Asks4 ev → ∀ f ∈ owedMadeBy ev, but f.bytes

theorem exempt_of_outside (outside : es.any insideOnly = false) : ∀ e ∈ es, Exempt but e :=
  fun e member inside => absurd inside (List.any_eq_false.mp outside e member)

/-- What makes an IPv4 message is about no IPv6 packet. -/
theorem JudgedStep.answered4 (step : JudgedStep c₀ st e st') : Answered4 c₀ st e st' := by
  by_cases asks : ∃ ev, wholeEvent e = some ev ∧ Asks4 ev
  · obtain ⟨ev, is_, asks⟩ := asks
    refine (step.2.2 (fun ev' p known judged => ?_) []).2.2.2.1
    cases Option.some.inj (is_.symm.trans known)
    cases ev <;> first | exact asks.elim | cases judged
  · exact .other fun ev is_ here => asks ⟨ev, is_, here⟩

/-- An event after which the host owes what it owed makes no message. -/
theorem JudgedStep.exempt (step : JudgedStep c₀ st e st') (same : st'.q.owed = st.q.owed) : Exempt but e :=
  fun _ ev is_ asks f made => by
    rw [List.self_eq_append_right.mp (same.symm.trans (step.answered4.kept ev is_ asks).owed)] at made
    cases made

private theorem owedMade_of_asks (step : IpNativeRoutedStep c₀ st e st') (is_ : wholeEvent e = some ev) (asks : Asks4 ev) :
    owedMade e = owedMadeBy ev := by
  cases e with
  | evolved e =>
    cases e <;> cases is_ <;> try rfl
    obtain ⟨⟨-, -, -, -, reports⟩, -⟩ := step
    rcases reports with ⟨_, report, -⟩ | ⟨_, report, -⟩ <;> (subst report; exact asks.elim)
  | inHost => cases is_; rfl
  | _ => cases is_

/-- An event that may make an IPv4 message or change a hop asks for one, ends an IPv4 reassembly, is a Redirect, or changes the
settings. -/
private theorem asks_of_touches (step : IpNativeRoutedStep c₀ st e st') (touches : e.touchesHops4 ≠ false)
    (setting : e.settingClock = none) (redirect : e.redirect4 = none) (none_ : ∀ ev, wholeEvent e = some ev → ¬ Asks4 ev) :
    ∃ now k owe, e = .orderedExpire4 now k owe := by
  have gateway {gateway4 learned} : ¬ ∃ address, e.rule = some (.setGateway4 gateway4 learned, address) := by
    rintro ⟨_, rule⟩
    cases e with
    | evolved e =>
      cases e <;> cases rule
      · exact step.1.1.1 trivial
      · exact step.1.1 trivial
      · exact step.1.1 trivial
      · obtain ⟨_, _, _, _, _, _, _, no, _⟩ := step.1; cases no
      · obtain ⟨_, _, _, _, no, _⟩ := step.1; cases no
      · obtain ⟨⟨-, -, -, -, ⟨_, no, -⟩ | ⟨_, no, -⟩⟩, -⟩ := step <;> cases no
    | inHost =>
      cases rule
      obtain ⟨_, _, move, -⟩ := step.inside
      exact move.about.elim (· rfl) (· rfl)
    | _ => cases rule
  have silent {ev} (is_ : wholeEvent e = some ev) : IpLayerTop.touchesHops4 ev = false := by
    have no := none_ ev is_
    cases ev <;> first | rfl | exact absurd trivial no | exact absurd ⟨_, rule_of_wholeEvent is_⟩ gateway
  cases e with
  | orderedExpire4 => exact ⟨_, _, _, rfl⟩
  | routedRedirect4 => cases redirect
  | inHost => exact absurd (silent rfl) touches
  | evolved e =>
    cases e with
    | commit => cases setting
    | setting call => cases call <;> first | exact absurd rfl touches | cases setting
    | configuredExpire4 => exact (Bool.false_ne_true step.2.1.symm).elim
    | normal | routed | taken | routedWrap4 | routedWrap6 => exact absurd (silent rfl) touches
    | _ => exact absurd rfl touches

/-- **An event that is accounted for and changes no settings keeps `Hops4`.** -/
theorem _root_.IpLayerTop.Hops4.accounted (before : Hops4 c₀ log st but) (step : IpNativeRoutedStep c₀ st e st')
    (accounted : Accounted c₀ log st e st') (setting : e.settingClock = none) (exempt : Exempt but e) :
    Hops4 c₀ (log ++ [e]) st' but := by
  obtain ⟨-, -, -, answered, -, orderly⟩ := accounted
  cases redirect : e.redirect4 with
  | some =>
    cases e with
    | routedRedirect4 => exact before.redirect step orderly.joined
    | _ => cases redirect
  | none =>
  refine before.next step setting redirect orderly.path (fun ev _ rule answers => (answered.kept ev (wholeEvent_of_rule rule) (by
    cases ev <;> trivial)).routes) ?_
  have same := (ipNativeRoutedStep_host4 setting step).1
  by_cases asks : ∃ ev, wholeEvent e = some ev ∧ Asks4 ev
  · obtain ⟨ev, is_, asks⟩ := asks
    have made := owedMade_of_asks step is_ asks
    refine before.hops.made same (made ▸ (answered.kept ev is_ asks).owed) fun f inside four => ?_
    obtain ⟨now, time, single, first⟩ := answered.routed ev is_ asks f (made ▸ inside) four.version
    cases e with
    | inHost => exact .inl (exempt rfl ev is_ asks f (made ▸ inside))
    | _ => exact .inr (.inr ⟨fun _ _ _ no => (by cases no), now, time,
        .of_first before.routes four.long (ipNativeRoutedStep_takes_other step (rule_of_wholeEvent is_)) single first⟩)
  by_cases still : e.touchesHops4 = false
  · exact before.hops.quiet step still
  obtain ⟨now, k, owe, rfl⟩ := asks_of_touches step still setting redirect fun ev is_ here => asks ⟨ev, is_, here⟩
  obtain ⟨_, _, _, _, _, ⟨rfl, _⟩ | ⟨_, _, _, _, -, -, _, _, _, -, -, -, each⟩, rfl⟩ := step
  · exact before.hops.left same fun f inside _ => by simpa using inside
  · refine before.hops.made same rfl fun f inside four => .inr (.inr ⟨fun _ _ _ no => (by cases no), now, rfl, ?_⟩)
    exact .of_first (address := {}) before.routes four.long (fun _ _ => rfl) (fun to_ => by cases to_) (by
      rw [hostConfigTaking_none]; exact orderedFirstHop_tried6.mpr (each f inside).2.2)

/-- So do such events. -/
theorem AccountedMore.hops4 (more : AccountedMore c₀ log st es st') (before : Hops4 c₀ log st but)
    (unset : ∀ e ∈ es, e.settingClock = none) (exempt : ∀ e ∈ es, Exempt but e) : Hops4 c₀ (log ++ es) st' but := by
  induction more with
  | nil => rwa [List.append_nil]
  | next _ step accounted grown =>
    obtain ⟨unset, last⟩ := List.forall_mem_append.mp unset
    obtain ⟨exempt, made⟩ := List.forall_mem_append.mp exempt
    rw [← List.append_assoc]
    exact (grown unset exempt).accounted step accounted (last _ (.head _)) (made _ (.head _))

end StackGlue.Poll
