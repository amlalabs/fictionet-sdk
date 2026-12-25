import StackProofs.Acceptance.WholeStack
import StackProofs.Top.Accept.RecordsOf
import StackProofs.Top.Glue.PollNetTraceStepLowerShown

/-! # Five settings change on record only by the call that asks

`SettingsAsked.groups`, `anyIp`, `timeout`, `station` and `learned`: a group joined or left, `any_ip`, the
reassembly timeout, the station's address and a neighbour come on IP's and Link's record only in the
call that asks for them, with what it asked.

`onlyAsked` says the five for one public call and every step it shows (`StepOf`), of what a step of the
model added to the records (`recordsSeen seen items`) when that step shows what the call's law says
(`PublicCall.LowerShown seen`). No theorem here says that the step the code made shows it.

The other fields of `SettingsAsked` are NOT proved here. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerTop LinkLayerForm

set_option autoImplicit false

namespace StackAcceptJoin

open StackGlue.Poll StackAccept

variable {p : PublicProfile}

/-- The five clauses of `SettingsAsked`, word for word. -/
structure OnlyAsked (step : Step) (more : Records) : Prop where
  groups : ∀ change answer, (change, answer) ∈ groupsIn more.ipLog → step.call = .group change answer
  anyIp : ∀ on reading, .evolved (.setting (.anyIp on reading)) ∈ more.ipLog → step.call = .anyIp on
  timeout : ∀ ms answer, .evolved (.setting (.timeout ms answer)) ∈ more.ipLog →
    ∃ asked, step.call = .reassemblyTimeout asked answer ∧ ms.val = asked.micros.val / 1000
  station : ∀ new, .station new ∈ more.linkLog → ∃ asked, step.call = .hardware (some asked) true ∧
    new.hw = asked.val.map _root_.Link.ofWire ∧ new.mac = _root_.Link.Calls.linkMacOrDefault asked
  learned : ∀ address mac, .neighbour address mac ∈ more.linkLog → ∃ a m, step.call = .learn4 a m ∧
    address = FictionetSpec.Ip.natBytes 4 a.val ∧ mac = m.val.map _root_.Link.ofWire

/-- They are the ones of the text. -/
theorem _root_.StackAccept.SettingsAsked.onlyAsked {s : Settings} {g : Program} {r more : Records} {step : Step}
    (asked : SettingsAsked s g r step more) : OnlyAsked step more :=
  ⟨asked.groups, asked.anyIp, asked.timeout, asked.station, asked.learned⟩

variable {before after : p.State} {call : PublicCall p before after} {seen : List (PublicObservation p)}

/-- A setting event of IP in what the call's law shows is the one the call asked for. -/
theorem ip_setting_asked (low : call.LowerShown seen) (ev : IpSettingEv)
    (here : .evolved (.setting ev) ∈ PublicObservation.ipSteps seen) :
    match ev with
    | .group told => shownBy call = .group told.call told.answer
    | .anyIp on _ => shownBy call = .anyIp on
    | .timeout ms answer => ∃ asked, shownBy call = .reassemblyTimeout asked answer ∧
        ms.val = asked.micros.val / 1000 := by
  cases call <;> simp only [PublicCall.LowerShown] at low
  case setAnyIp => rw [low.2] at here; cases List.mem_singleton.mp here; exact rfl
  case joinGroup4 => rw [low.2] at here; cases List.mem_singleton.mp here; exact rfl
  case joinGroup6 => rw [low.2] at here; cases List.mem_singleton.mp here; exact rfl
  case leaveGroup4 => rw [low.2] at here; cases List.mem_singleton.mp here; exact rfl
  case leaveGroup6 => rw [low.2] at here; cases List.mem_singleton.mp here; exact rfl
  case setReassemblyTimeout =>
    rw [low.2] at here; cases List.mem_singleton.mp here; exact ⟨_, rfl, StackEffect.millis_val _⟩
  all_goals first
    | (rw [low.2] at here; cases here)
    | (rw [low.1] at here; cases here)
    | obtain ⟨_, quiet⟩ := low
      exact absurd rfl (quiet.noIpSetting _ here ev)
    | exact absurd rfl (low.1 _ here ev)

/-- A station address or a neighbour among Link's events in what the call's law shows is the one the
call gave. -/
theorem link_setting_asked (low : call.LowerShown seen) (e : LinkConfigEv)
    (here : e ∈ PublicObservation.linkSteps seen) :
    (∀ address, e = .directSetAddress address → ∃ asked, shownBy call = .hardware (some asked) true ∧
      address.hw = asked.val.map _root_.Link.ofWire ∧ address.mac = _root_.Link.Calls.linkMacOrDefault asked) ∧
    (∀ a m clock, e = .directLearn4 a m clock → shownBy call = .learn4 a m) := by
  cases call <;> simp only [PublicCall.LowerShown] at low
  case setHardwareAddr =>
    obtain ⟨-, none_ | ⟨station, valid, rfl, rfl, link⟩⟩ := low
    · rw [none_] at here; cases here
    · rw [link] at here
      obtain rfl := List.mem_singleton.mp here
      obtain ⟨set, is, hw, mac⟩ := setAddressEv_reads station valid
      refine ⟨fun address same => ⟨station, rfl, ?_⟩, fun _ _ _ no => ?_⟩
      · cases is.symm.trans same
        exact ⟨hw, mac⟩
      · cases is.symm.trans no
  case learnNeighbour4 =>
    obtain ⟨-, shown⟩ := low
    unfold LearnShown at shown
    split at shown
    · rw [shown] at here; cases here
    · obtain ⟨own, -, ⟨-, is⟩ | ⟨-, is⟩⟩ := shown <;> rw [is] at here
      · obtain ⟨_, -, rfl⟩ := List.mem_map.mp here
        exact ⟨fun _ => nofun, fun _ _ _ => nofun⟩
      · rcases List.mem_append.mp here with normal | last
        · obtain ⟨_, -, rfl⟩ := List.mem_map.mp normal
          exact ⟨fun _ => nofun, fun _ _ _ => nofun⟩
        · obtain rfl := List.mem_singleton.mp last
          exact ⟨fun _ => nofun, fun _ _ _ same => by cases same; rfl⟩
  all_goals first
    | (rw [low.1] at here; cases here)
    | obtain ⟨_, quiet⟩ := low
      exact ⟨fun a same => absurd same ((quiet.linkNormal e here).quiet.1 a),
        fun a m clock same => absurd same ((quiet.linkNormal e here).quiet.2.1 a m clock)⟩
    | exact ⟨fun a same => absurd same ((low.2.1 e here).1 a),
        fun a m clock same => absurd same ((low.2.1 e here).2.1 a m clock)⟩

/-- **The five clauses for one public call**, of what a step that shows the call's law added to the
records. -/
theorem onlyAsked (low : call.LowerShown seen) {step : Step} (shown : StepOf call step) (items : List UdpItem) :
    OnlyAsked step (recordsSeen seen items) where
  groups := by
    intro change answer mem
    obtain ⟨e, here, is⟩ := List.mem_filterMap.mp mem
    split at is
    · cases is
      rw [shown.said]
      exact ip_setting_asked low _ here
    · cases is
  anyIp := by
    intro on reading here
    rw [shown.said]
    exact ip_setting_asked low _ here
  timeout := by
    intro ms answer here
    rw [shown.said]
    exact ip_setting_asked low _ here
  station := by
    intro new here
    obtain ⟨e, logged, is⟩ := List.mem_map.mp here
    rw [shown.said]
    cases e with
    | normal e => cases e <;> cases is
    | directSetAddress address =>
      cases is
      exact (link_setting_asked low _ logged).1 address rfl
    | _ => cases is
  learned := by
    intro address mac here
    obtain ⟨e, logged, is⟩ := List.mem_map.mp here
    rw [shown.said]
    cases e with
    | normal e => cases e <;> cases is
    | directLearn4 a m clock =>
      cases is
      exact ⟨a, m, (link_setting_asked low _ logged).2 a m clock rfl, rfl, rfl⟩
    | _ => cases is

#print axioms onlyAsked

end StackAcceptJoin
