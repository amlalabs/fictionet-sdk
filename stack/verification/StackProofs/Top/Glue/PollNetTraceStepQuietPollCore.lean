import StackProofs.Top.Glue.PollNetTraceReplay
import StackProofs.Top.Glue.PollNetTraceStepQuietEventCore
import StackProofs.Top.Glue.PollPublicPollJoinParts

/-! # Quiet Link and IP event predicate for public poll steps

Every step inside a poll (`poll`, `pollEgress`, `pollIngressSingle`,
`pollMaintenance`) leaves `cx.addressing` unchanged, never turns a clean
`changed = false` interface dirty, emits no IP setting event, emits no Link
station or neighbour event, emits only quiet IP and normal Link events when no
deferred configuration was pending (`before.ifaceState.changed = false`), and
attributes every IP configuration commit to a deferred `routes_due` call.
What UDP logged in the step reads as what crossed its sides in the step (`PublicUdpCrossing`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerTop LinkLayerForm UdpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

/-- Quiet-log invariant preserved across every native step of a public poll. -/
structure PublicPollQuiet {p : PublicProfile} (before after : p.State)
    (seen : List (PublicObservation p)) (prior : List PublicUdpSend) : Prop where
  changed : after.ifaceState.changed = true → before.ifaceState.changed = true
  addressing : after.ifaceState.cx.addressing = before.ifaceState.cx.addressing
  noIpSetting : ∀ e ∈ PublicObservation.ipSteps seen, ∀ ev, e ≠ .evolved (.setting ev)
  linkQuiet : ∀ e ∈ PublicObservation.linkSteps seen, LinkEvQuiet e
  whenUnchanged : before.ifaceState.changed = false →
    (∀ e ∈ PublicObservation.ipSteps seen, IpEvQuiet e) ∧
    (∀ e ∈ PublicObservation.linkSteps seen, LinkEvNormal e)
  /-- A commit is that of the deferred configuration, which ran at a reached state with the addressing owed. -/
  commitOfRoutes : ∀ ch, .evolved (.commit ch) ∈ PublicObservation.ipSteps seen →
    before.ifaceState.changed = true ∧
    ∃ (timed : p.State) (m : PublicModel p) (configured : p.Iface),
      PublicReached p timed m ∧
      iface.InterfaceOf.routes_due timed.ifaceState = ok configured ∧
      timed.ifaceState.cx.addressing = before.ifaceState.cx.addressing ∧
      ch = commitOf timed.ifaceState.stack configured.stack
  udpCrossed : ∃ crossed, PublicUdpCrossing prior (PublicObservation.udps seen) crossed

theorem PublicPollQuiet.refl {p : PublicProfile} (state : p.State) {prior : List PublicUdpSend} :
    PublicPollQuiet state state [] prior where
  changed := id
  addressing := rfl
  noIpSetting _ h := nomatch h
  linkQuiet _ h := nomatch h
  whenUnchanged _ := ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  commitOfRoutes _ h := nomatch h
  udpCrossed := ⟨[], .nil⟩

theorem PublicPollQuiet.of_normal {p : PublicProfile} {before after : p.State}
    {seen : List (PublicObservation p)} {prior : List PublicUdpSend}
    (hch : after.ifaceState.changed = before.ifaceState.changed)
    (haddr : after.ifaceState.cx.addressing = before.ifaceState.cx.addressing)
    (hip : ∀ e ∈ PublicObservation.ipSteps seen, IpEvQuiet e)
    (hlink : ∀ e ∈ PublicObservation.linkSteps seen, LinkEvNormal e)
    (udp : ∃ crossed, PublicUdpCrossing prior (PublicObservation.udps seen) crossed) :
    PublicPollQuiet before after seen prior where
  changed h := hch ▸ h
  addressing := haddr
  noIpSetting e he := (hip e he).1
  linkQuiet e he := (hlink e he).quiet
  whenUnchanged _ := ⟨hip, hlink⟩
  commitOfRoutes ch hmem := ((hip _ hmem).2 ch rfl).elim
  udpCrossed := udp

theorem PublicPollQuiet.of_empty {p : PublicProfile} {before after : p.State}
    {seen : List (PublicObservation p)} {prior : List PublicUdpSend}
    (hch : after.ifaceState.changed = before.ifaceState.changed)
    (haddr : after.ifaceState.cx.addressing = before.ifaceState.cx.addressing)
    (hip : PublicObservation.ipSteps seen = [])
    (hlink : PublicObservation.linkSteps seen = [])
    (udp : PublicObservation.udps seen = [] := by rfl) :
    PublicPollQuiet before after seen prior :=
  .of_normal hch haddr (by rw [hip]; exact fun _ h => nomatch h) (by rw [hlink]; exact fun _ h => nomatch h)
    ⟨[], by rw [udp]; exact .nil⟩

theorem PublicPollQuiet.trans {p : PublicProfile} {a b c : p.State}
    {seen₁ seen₂ : List (PublicObservation p)} {prior : List PublicUdpSend}
    (h₁ : PublicPollQuiet a b seen₁ prior)
    (h₂ : PublicPollQuiet b c seen₂ (prior ++ (PublicObservation.udps seen₁).sends)) :
    PublicPollQuiet a c (seen₁ ++ seen₂) prior where
  changed hc := h₁.changed (h₂.changed hc)
  addressing := h₂.addressing.trans h₁.addressing
  noIpSetting e he := by
    rw [PublicObservation.ipSteps, List.filterMap_append] at he
    rcases List.mem_append.mp he with h | h
    · exact h₁.noIpSetting e h
    · exact h₂.noIpSetting e h
  linkQuiet e he := by
    rw [PublicObservation.linkSteps, List.filterMap_append] at he
    rcases List.mem_append.mp he with h | h
    · exact h₁.linkQuiet e h
    · exact h₂.linkQuiet e h
  whenUnchanged ha := by
    have hb : b.ifaceState.changed = false := by
      cases hbc : b.ifaceState.changed with
      | false => rfl
      | true => exact absurd (h₁.changed hbc) (by rw [ha]; decide)
    obtain ⟨hip₁, hlink₁⟩ := h₁.whenUnchanged ha
    obtain ⟨hip₂, hlink₂⟩ := h₂.whenUnchanged hb
    refine ⟨fun e he => ?_, fun e he => ?_⟩
    · rw [PublicObservation.ipSteps, List.filterMap_append] at he
      rcases List.mem_append.mp he with h | h
      · exact hip₁ e h
      · exact hip₂ e h
    · rw [PublicObservation.linkSteps, List.filterMap_append] at he
      rcases List.mem_append.mp he with h | h
      · exact hlink₁ e h
      · exact hlink₂ e h
  commitOfRoutes ch he := by
    rw [PublicObservation.ipSteps, List.filterMap_append] at he
    rcases List.mem_append.mp he with h | h
    · exact h₁.commitOfRoutes ch h
    · obtain ⟨hb, timed, m, configured, reached, hdue, haddr, hch⟩ := h₂.commitOfRoutes ch h
      exact ⟨h₁.changed hb, timed, m, configured, reached, hdue, haddr.trans h₁.addressing, hch⟩
  udpCrossed := by
    obtain ⟨_, first⟩ := h₁.udpCrossed
    obtain ⟨_, next⟩ := h₂.udpCrossed
    rw [PublicObservation.udps, List.filterMap_append]
    exact ⟨_, first.append next⟩

#print axioms PublicPollQuiet.trans

end StackGlue.Poll
