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
No event is a call of the program on TCP or UDP, or a datagram it sent.
What UDP logged in the step reads as what crossed its sides in the step (`PublicUdpCrossing`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerTop LinkLayerForm UdpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

/-- An event of a call of the program on TCP: the call, or its answer. -/
def TcpUserEvent : TcpLayerTopJoin.LayerEvSettle → Prop
  | .above (.call (.inl _)) | .up (.answer (.inl _)) => True
  | _ => False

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
  /-- No program called TCP, and TCP answered none. -/
  noUserCall : ∀ e ∈ PublicObservation.tcps seen, ¬ TcpUserEvent e
  /-- The program sent no datagram. -/
  noSend : (PublicObservation.udps seen).sends = []
  udpCrossed : ∃ crossed, PublicUdpCrossing prior (PublicObservation.udps seen) crossed
  /-- No program called UDP, and UDP answered none. -/
  noUdpCall : ∀ item ∈ (PublicObservation.udps seen).model, ¬ UdpUserEvent item

theorem PublicPollQuiet.refl {p : PublicProfile} (state : p.State) {prior : List PublicUdpSend} :
    PublicPollQuiet state state [] prior where
  changed := id
  addressing := rfl
  noIpSetting _ h := nomatch h
  linkQuiet _ h := nomatch h
  whenUnchanged _ := ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  commitOfRoutes _ h := nomatch h
  noUserCall _ h := nomatch h
  noSend := rfl
  udpCrossed := ⟨[], .nil⟩
  noUdpCall _ h := nomatch h

theorem PublicPollQuiet.of_normal {p : PublicProfile} {before after : p.State}
    {seen : List (PublicObservation p)} {prior : List PublicUdpSend}
    (hch : after.ifaceState.changed = before.ifaceState.changed)
    (haddr : after.ifaceState.cx.addressing = before.ifaceState.cx.addressing)
    (hip : ∀ e ∈ PublicObservation.ipSteps seen, IpEvQuiet e)
    (hlink : ∀ e ∈ PublicObservation.linkSteps seen, LinkEvNormal e)
    (udp : ∃ crossed, PublicUdpCrossing prior (PublicObservation.udps seen) crossed)
    (calls : ∀ e ∈ PublicObservation.tcps seen, ¬ TcpUserEvent e) (sends : (PublicObservation.udps seen).sends = [])
    (udpCalls : ∀ item ∈ (PublicObservation.udps seen).model, ¬ UdpUserEvent item) :
    PublicPollQuiet before after seen prior where
  changed h := hch ▸ h
  addressing := haddr
  noIpSetting e he := (hip e he).1
  linkQuiet e he := (hlink e he).quiet
  whenUnchanged _ := ⟨hip, hlink⟩
  commitOfRoutes ch hmem := ((hip _ hmem).2 ch rfl).elim
  noUserCall := calls
  noSend := sends
  udpCrossed := udp
  noUdpCall := udpCalls

theorem PublicPollQuiet.of_empty {p : PublicProfile} {before after : p.State}
    {seen : List (PublicObservation p)} {prior : List PublicUdpSend}
    (hch : after.ifaceState.changed = before.ifaceState.changed)
    (haddr : after.ifaceState.cx.addressing = before.ifaceState.cx.addressing)
    (hip : PublicObservation.ipSteps seen = [])
    (hlink : PublicObservation.linkSteps seen = [])
    (udp : PublicObservation.udps seen = [] := by rfl)
    (calls : ∀ e ∈ PublicObservation.tcps seen, ¬ TcpUserEvent e := by exact fun _ h => nomatch h) :
    PublicPollQuiet before after seen prior :=
  .of_normal hch haddr (by rw [hip]; exact fun _ h => nomatch h) (by rw [hlink]; exact fun _ h => nomatch h)
    ⟨[], by rw [udp]; exact .nil⟩ calls (by rw [udp]; rfl) (by rw [udp]; exact fun _ h => nomatch h)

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
  noUdpCall item hi := by
    rw [PublicObservation.udps_append, PublicUdpLog.model_append] at hi
    rcases List.mem_append.mp hi with h | h
    · exact h₁.noUdpCall item h
    · exact h₂.noUdpCall item h
  commitOfRoutes ch he := by
    rw [PublicObservation.ipSteps, List.filterMap_append] at he
    rcases List.mem_append.mp he with h | h
    · exact h₁.commitOfRoutes ch h
    · obtain ⟨hb, timed, m, configured, reached, hdue, haddr, hch⟩ := h₂.commitOfRoutes ch h
      exact ⟨h₁.changed hb, timed, m, configured, reached, hdue, haddr.trans h₁.addressing, hch⟩
  noUserCall e he := by
    rw [PublicObservation.tcps, List.filterMap_append] at he
    exact (List.mem_append.mp he).elim (h₁.noUserCall e) (h₂.noUserCall e)
  noSend := by
    rw [PublicObservation.udps, List.filterMap_append, PublicUdpLog.sends_append]
    exact List.append_eq_nil_iff.mpr ⟨h₁.noSend, h₂.noSend⟩
  udpCrossed := by
    obtain ⟨_, first⟩ := h₁.udpCrossed
    obtain ⟨_, next⟩ := h₂.udpCrossed
    rw [PublicObservation.udps, List.filterMap_append]
    exact ⟨_, first.append next⟩

#print axioms PublicPollQuiet.trans

end StackGlue.Poll
