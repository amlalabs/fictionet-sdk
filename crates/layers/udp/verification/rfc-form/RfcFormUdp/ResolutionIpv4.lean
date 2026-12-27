import RfcFormUdp.ResolutionForm

/-! IPv4 sends never acquire an IPv6 resolution marker. -/

set_option autoImplicit false

namespace Udp.Host

/-- IPv4 packets in a resolution-aware run are still ordinary ready sends. -/
def Ipv4SendsReady (pending : List PendingSend) : Prop :=
  ∀ packet ∈ pending, packet.request.destination.isV4 = true → packet.resolution = .ready

private theorem Ipv4SendsReady.remove {earlier later : List PendingSend} {packet : PendingSend}
    (before : Ipv4SendsReady (earlier ++ packet :: later)) :
    Ipv4SendsReady (earlier ++ later) := by
  intro entry member ipv4
  apply before entry _ ipv4
  rcases List.mem_append.mp member with here | there
  · exact List.mem_append_left _ here
  · exact List.mem_append_right _ (List.mem_cons_of_mem _ there)

private theorem Ipv4SendsReady.ordinary {Message : Type} {host : State} {ev : Ev Message}
    {before after : List PendingSend} (ready : Ipv4SendsReady before)
    (advance : pendingSendsStep host ev before after) : Ipv4SendsReady after := by
  cases ev with
  | step e r =>
    change after = before.map (PendingSend.after host e r) at advance
    subst after
    intro entry member ipv4
    obtain ⟨old, here, rfl⟩ := List.mem_map.mp member
    exact ready old here ipv4
  | take f request source =>
    change after = before ++ [⟨request, source, .ready, false⟩] at advance
    subst after
    intro entry member ipv4
    rcases List.mem_append.mp member with prior | appended
    · exact ready entry prior ipv4
    · obtain rfl := List.mem_singleton.mp appended
      rfl
  | send _ _ _ _ | failSend _ _ _ _ | failEnded _ _ _ _ =>
    obtain ⟨earlier, packet, later, rfl, _, _, _, rfl⟩ := advance
    exact ready.remove
  | _ =>
    change after = before at advance
    subst after
    exact ready

private theorem Ipv4SendsReady.notice {before after : List PendingSend} {input : ResolutionInput}
    (ready : Ipv4SendsReady before) (step : ResolutionStep before input after) :
    Ipv4SendsReady after := by
  cases step with
  | waiting selected =>
    cases selected with
    | wait earlier later packet ipv6 =>
      intro entry member ipv4
      rcases List.mem_append.mp member with here | there
      · exact ready entry (List.mem_append_left _ here) ipv4
      · rcases List.mem_cons.mp there with rfl | tail
        · simp only [ipv6, Bool.false_eq_true] at ipv4
        · exact ready entry (List.mem_append_right _ (List.mem_cons_of_mem _ tail)) ipv4
  | failed token =>
    intro packet member ipv4
    obtain ⟨old, here, rfl⟩ := List.mem_map.mp member
    change old.request.destination.isV4 = true at ipv4
    change old.resolution.recordFailure token = .ready
    rw [ready old here ipv4]
    rfl

private theorem Ipv4SendsReady.refill {before after : List PendingSend} {q q' : Run}
    (ready : Ipv4SendsReady before) (refill : QueueResolutionError q before q' after) :
    Ipv4SendsReady after := by
  cases refill
  exact ready.remove

theorem ResolutionEvent.ipv4_ready {Message : Type} {facts : Facts}
    {before after : RunWithResolution} {ev : ResolutionEvent Message}
    (step : ResolutionEvent.step facts before ev after) (ready : Ipv4SendsReady before.pending) :
    Ipv4SendsReady after.pending := by
  cases ev with
  | ordinary e => exact ready.ordinary step.2.2.2.2
  | notice notice => exact ready.notice step.2.2.2
  | refill =>
    have queued : QueueResolutionError before.udp before.pending after.udp after.pending := step.2.2
    exact ready.refill queued

theorem Ipv4SendsReady.of_run {Message : Type} {facts : Facts}
    {log : List (ResolutionEvent Message)} {state : RunWithResolution}
    (run : Machines.Rfc.Runs (fun q : RunWithResolution =>
      facts.Coherent ∧ q = { udp := { host := { ports := [] } } }) (ResolutionEvent.step facts) log state) :
    Ipv4SendsReady state.pending := by
  induction run with
  | nil base =>
    rw [base.2]
    intro _ member
    cases member
  | snoc _ step ih => exact ResolutionEvent.ipv4_ready step ih

end Udp.Host
