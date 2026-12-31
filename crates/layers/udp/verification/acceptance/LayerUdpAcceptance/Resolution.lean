import LayerUdpAcceptance.Runs
import RfcFormUdp.ResolutionForm

/-! A trace with no resolution notices retains the ordinary UDP rules used
by the acceptance example. -/

set_option autoImplicit false

namespace UdpLayerAcceptance

open Udp.Host Machines

def ordinaryEvent {M : Type} : ResolutionEvent M → Option (Ev M)
  | .ordinary event => some event
  | _ => none

def ordinaryInput {M : Type} : Sum (FromIp M) ResolutionInput → Option (FromIp M)
  | .inl input => some input
  | .inr _ => none

theorem ordinary_reads {M : Type} (events : List (ResolutionEvent M)) :
    ((events.filterMap ordinaryEvent).flatMap Ev.below =
      (events.flatMap ResolutionEvent.below).filterMap ordinaryInput) ∧
    (events.filterMap ordinaryEvent).flatMap Ev.above = events.flatMap ResolutionEvent.above ∧
    (events.filterMap ordinaryEvent).flatMap Ev.up = events.flatMap ResolutionEvent.up ∧
    (events.filterMap ordinaryEvent).flatMap Ev.down = events.flatMap ResolutionEvent.down := by
  induction events with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons event tail ih =>
    obtain ⟨below, above, up, down⟩ := ih
    cases event <;>
      simp [ordinaryEvent, ordinaryInput, ResolutionEvent.below, ResolutionEvent.above,
        ResolutionEvent.up, ResolutionEvent.down, List.filterMap_cons, List.filterMap_append, List.filterMap_map,
        Function.comp_def, below, above, up, down]

private def NoFailed (pending : List PendingSend) : Prop :=
  ∀ packet ∈ pending, packet.resolution.isFailed = false

private theorem no_failed_remove {a b : List PendingSend} {packet : PendingSend}
    (clean : NoFailed (a ++ packet :: b)) : NoFailed (a ++ b) := by
  intro p member
  apply clean
  rcases List.mem_append.mp member with first | last
  · exact List.mem_append_left _ first
  · exact List.mem_append_right _ (List.mem_cons_of_mem _ last)

private theorem no_failed_ordinary {M : Type} {host : State} {before after : List PendingSend}
    {event : Ev M} (step : pendingSendsStep host event before after) (clean : NoFailed before) :
    NoFailed after := by
  cases event with
  | step e r =>
    change after = before.map (PendingSend.after host e r) at step
    subst after
    intro packet member
    obtain ⟨old, here, rfl⟩ := List.mem_map.mp member
    exact clean old here
  | take _ request source slot =>
    change after = before ++ [⟨request, source, slot, .ready, false⟩] at step
    subst after
    intro packet member
    rcases List.mem_append.mp member with first | last
    · exact clean packet first
    · obtain rfl := List.mem_singleton.mp last
      rfl
  | send _ _ _ _ | failSend _ _ _ _ | failEnded _ _ _ _ =>
    obtain ⟨_, _, _, rfl, _, _, _, rfl⟩ := step
    exact no_failed_remove clean
  | _ =>
    change after = before at step
    subst after
    exact clean

private theorem no_failed_refill {before after : Run} {pending remaining : List PendingSend}
    (clean : NoFailed pending) (step : QueueResolutionError before pending after remaining) :
    False := by
  cases step
  have ready := clean _ (List.mem_append_right _ (List.mem_cons_self ..))
  simp [*, SendResolution.isFailed] at ready

theorem ordinary_run {M : Type} {facts : Facts} {events : List (ResolutionEvent M)}
    {q : RunWithResolution}
    (run : Rfc.Runs (fun q : RunWithResolution =>
      facts.Coherent ∧ q = { udp := { host := { ports := [] }, sockets := facts.sockets } }) (ResolutionEvent.step facts) events q)
    (noNotice : ∀ notice, Sum.inr notice ∉ events.flatMap ResolutionEvent.below) :
    Rfc.Runs (fun q : Run => facts.Coherent ∧ q = { host := { ports := [] }, sockets := facts.sockets })
      (fun q e q' => e.Factual facts q ∧ RunStep q e q') (events.filterMap ordinaryEvent) q.udp := by
  suffices Rfc.Runs (fun q : Run => facts.Coherent ∧ q = { host := { ports := [] }, sockets := facts.sockets })
      (fun q (e : Ev M) q' => e.Factual facts q ∧ RunStep q e q')
      (events.filterMap ordinaryEvent) q.udp ∧ NoFailed q.pending from this.1
  induction run with
  | nil start =>
    rw [start.2]
    exact ⟨.nil ⟨start.1, rfl⟩, fun _ member => nomatch member⟩
  | @snoc log before after event _ step ih =>
    have prior := ih (fun n member =>
      noNotice n (by rw [List.flatMap_append]; exact List.mem_append_left _ member))
    cases event with
    | ordinary e =>
      refine ⟨?_, no_failed_ordinary step.2.2.2.2 prior.2⟩
      simpa only [List.filterMap_append, List.filterMap_cons, List.filterMap_nil, ordinaryEvent] using
        Rfc.Runs.snoc prior.1 ⟨step.2.2.1, step.2.2.2.1⟩
    | notice n =>
      exact (noNotice n (by rw [List.flatMap_append]; simp [ResolutionEvent.below])).elim
    | refill =>
      have refill : QueueResolutionError before.udp before.pending after.udp after.pending := step.2.2
      exact (no_failed_refill prior.2 refill).elim

end UdpLayerAcceptance
