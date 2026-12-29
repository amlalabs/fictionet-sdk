import RfcFormLinkCalls.Memory

/-! # A link that answers every request with `Done` is refused

The wrong link of the acceptance test of `owned_link_meets_rfc`: asked for its parameters it gives none. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open _root_.Link.Calls (LinkMemory)

set_option autoImplicit false

namespace LinkLayerAcceptance

/-- An event that answers a question for the parameters gives them. -/
private theorem answer_of_question {c : _root_.Link.Calls.Config} {e : _root_.Link.Calls.Ev}
    (asked : _root_.Link.Calls.Above.queryParameters ∈ (_root_.Link.Calls.rfc c).above e) :
    ∃ p, _root_.Link.Calls.Up.answerParameters p ∈ (_root_.Link.Calls.rfc c).up e := by
  cases e with
  | queryParameters p => exact ⟨p, List.mem_singleton.mpr rfl⟩
  | station se =>
    cases se <;> first
      | exact absurd asked List.not_mem_nil
      | (have h := List.mem_singleton.mp asked; cases h)
  | _ => first
      | exact absurd asked List.not_mem_nil
      | (have h := List.mem_singleton.mp asked; cases h)

/-- A link whose every call answers `Done` meets the rules of no configuration. -/
theorem deaf_call_refused {m : LinkMemory} {c : _root_.Link.Calls.Config} {s₀ : m.State} {bound back backUp sized sizedDown}
    {Rel : m.State → List _root_.Link.Calls.Ev → _ → Prop} (start : Rel s₀ [] [])
    (meets : Machines.Calls.MeetsRfc m.takes
      (Machines.Calls.Api.mk (fun s _ _ => ok (fictionet_interface_packets.LinkAnswer.Done, s)) fun _ _ => True)
      (_root_.Link.Calls.rfc c) _root_.Link.Calls.linkReading bound back backUp Rel sized sizedDown) : False := by
  obtain ⟨answer, s1, es, answered, related, -, -⟩ :=
    meets.call 0#u64 fictionet_interface_packets.LinkCall.Parameters trivial start
  rw [ok.injEq, Prod.mk.injEq] at answered
  obtain ⟨rfl, -⟩ := answered
  have kept := meets.kept related
  have above := kept.above
  have up := kept.up
  simp only [List.nil_append, Machines.Calls.tookAbove, Machines.Calls.ups, List.filterMap, Machines.Calls.Ev.asUp,
    _root_.Link.Calls.linkReading] at above up
  obtain ⟨e, among, asked⟩ : ∃ e ∈ es, _root_.Link.Calls.Above.queryParameters ∈ (_root_.Link.Calls.rfc c).above e :=
    List.mem_flatMap.mp (by rw [above]; simp)
  obtain ⟨p, gives⟩ := answer_of_question asked
  have made : _root_.Link.Calls.Up.answerParameters p ∈ (_root_.Link.Calls.rfc c).madeUp es :=
    List.mem_flatMap.mpr ⟨e, among, gives⟩
  generalize (_root_.Link.Calls.rfc c).madeUp es = ups at up made
  cases up with
  | cons first rest =>
    cases rest
    dsimp only at first
    rw [← List.mem_singleton.mp made] at first
    cases first

end LinkLayerAcceptance
