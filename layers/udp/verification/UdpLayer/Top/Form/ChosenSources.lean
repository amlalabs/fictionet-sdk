import UdpLayer.Top.Form.RetainedLaws

/-! # With the settings never changed, a queued send's reported source is still the chosen one

`SourcesChosen facts run` says that every send that waits would be given, now, the source reported
for it. While no event sets the settings it holds (`sourcesChosen_step`), so judging a send at the
source reported for it (`RetainedSendAllowed`) is judging it as `rfc/udp` does
(`retainedSend_projects_of_chosen`, `retainedRefuse_projects_of_chosen`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_udp
open UdpLayerSim UdpLayerRfc Machines Machines.Calls

set_option autoImplicit false

namespace UdpLayerTop

/-- The source reported for each send taken is the one `rfc/udp` gives it under `facts`, whatever
ports are bound. -/
def SourcesChosen (facts : Udp.Host.Facts) (run : Udp.Host.Run) : Prop :=
  ∀ t ∈ run.sending, ∀ src, t.source = some src →
    ∀ ports boots, Udp.Host.sendSource (facts.sendFacts ports boots t.req) t.req = some src

/-- Under coherent facts the source of a send does not depend on the ports bound. -/
theorem sendSource_ports {facts : Udp.Host.Facts} (coherent : facts.Coherent)
    (ports boots ports' boots' : List Udp.Host.ReceivePort) (req : Udp.Host.SendRequest) :
    Udp.Host.sendSource (facts.sendFacts ports boots req) req =
      Udp.Host.sendSource (facts.sendFacts ports' boots' req) req := by
  obtain ⟨_, _, _, _, _, _, _, sends⟩ := coherent
  have one := (sends ports boots req).2.2.2.2.2.2.2.2.1
  have two := (sends ports' boots' req).2.2.2.2.2.2.2.2.1
  simp only [Udp.Host.sendSource, one, two]

/-- Fewer sends taken keep `SourcesChosen`. -/
theorem SourcesChosen.of_subset {facts : Udp.Host.Facts} {run next : Udp.Host.Run}
    (chosen : SourcesChosen facts run) (fewer : ∀ t ∈ next.sending, t ∈ run.sending) :
    SourcesChosen facts next :=
  fun t member => chosen t (fewer t member)

theorem mem_of_removed {α : Type} {pre post : List α} {x t : α}
    (member : t ∈ pre ++ post) : t ∈ pre ++ x :: post := by
  rcases List.mem_append.mp member with here | there
  · exact List.mem_append_left _ here
  · exact List.mem_append_right _ (List.mem_cons_of_mem _ there)

/-- An event of the pinned form keeps `SourcesChosen`. -/
theorem sourcesChosen_step {facts : Udp.Host.Facts} (coherent : facts.Coherent)
    {before after : Udp.Host.RunWithResolution} {event : Udp.Host.ResolutionEvent Msg}
    (chosen : SourcesChosen facts before.udp)
    (step : Udp.Host.ResolutionEvent.step facts before event after) :
    SourcesChosen facts after.udp := by
  obtain ⟨_, _, step⟩ := step
  cases event with
  | notice _ => rw [show after.udp = before.udp from step.1]; exact chosen
  | refill =>
    refine chosen.of_subset fun t member => ?_
    change Udp.Host.QueueResolutionError before.udp before.pending after.udp after.pending at step
    generalize after.udp = next at step member
    generalize after.pending = rest at step
    generalize before.pending = held at step
    cases step with
    | queue packet pre post resolution failure room pending =>
      rw [pending]
      dsimp only at member
      rw [List.map_append] at member
      rw [List.map_append, List.map_cons]
      exact mem_of_removed member
  | ordinary event =>
    obtain ⟨factual, step, _⟩ := step
    cases event with
    | step e r =>
      have sending := (Udp.Host.runStep_step_iff.mp step).sending
      intro t member src reported
      rw [sending] at member
      obtain ⟨old, held, rfl⟩ := List.mem_map.mp member
      exact chosen old held src reported
    | take f req rep =>
      have fields := Udp.Host.runStep_take_iff.mp step
      intro t member src reported ports boots
      rw [fields.sending] at member
      rcases List.mem_append.mp member with held | added
      · exact chosen t held src reported ports boots
      · obtain rfl := List.mem_singleton.mp added
        obtain ⟨o, _, _, _, _, _, _, _, _, _, source, agrees, _⟩ := fields.allowed
        dsimp only at reported ⊢
        rw [sendSource_ports coherent ports boots before.udp.host.ports before.udp.host.bootstrap,
          ← show f = facts.sendFacts before.udp.host.ports before.udp.host.bootstrap req from factual,
          source, agrees src reported]
    | send f req rep o =>
      obtain ⟨pre, post, was, is⟩ := (Udp.Host.runStep_send_iff.mp step).held
      exact chosen.of_subset fun t member => by rw [was]; rw [is] at member; exact mem_of_removed member
    | failSend f req rep r =>
      obtain ⟨pre, post, was, is⟩ := (Udp.Host.runStep_failSend_iff.mp step).held
      exact chosen.of_subset fun t member => by rw [was]; rw [is] at member; exact mem_of_removed member
    | failEnded f req rep r =>
      obtain ⟨pre, post, was, is⟩ := (Udp.Host.runStep_failEnded_iff.mp step).held
      exact chosen.of_subset fun t member => by rw [was]; rw [is] at member; exact mem_of_removed member
    | takeError reason =>
      exact chosen.of_subset fun t member => by
        rwa [(Udp.Host.runStep_takeError_iff.mp step).sending] at member
    | deliverError reason =>
      exact chosen.of_subset fun t member => by
        rwa [(Udp.Host.runStep_deliverError_iff.mp step).sending] at member
    | upperRefusal => rw [show after.udp = before.udp from step]; exact chosen

/-- A send given to IP from the source reported for it is one `rfc/udp` gives, when that source is
the chosen one. -/
theorem retainedSend_projects_of_chosen {fNow : Udp.Host.SendFacts} {t : Udp.Host.Taken}
    {src : Udp.Host.Address} {out : Udp.Host.IpSend} (reported : t.source = some src)
    (going : t.ended = false) (chosen : Udp.Host.sendSource fNow t.req = some src)
    (allowed : RetainedSendAllowed fNow t (.sent out (some src))) :
    RetainedEventProjects (.retainedSend fNow t.req src out) := by
  refine retainedSend_projects_of_compatible reported going allowed ?_
  cases named : t.req.source with
  | some a => left; simpa only [Udp.Host.sendSource, named] using chosen
  | none => right; exact ⟨rfl, by simpa only [Udp.Host.sendSource, named] using chosen⟩

/-- A send refused at the source reported for it is one `rfc/udp` refuses for that reason, when
that source is the chosen one, under coherent facts. -/
theorem retainedRefuse_projects_of_chosen {facts : Udp.Host.Facts} (coherent : facts.Coherent)
    {ports boots : List Udp.Host.ReceivePort} {t : Udp.Host.Taken} {r : Udp.Host.SendRefusal}
    (chosen : ∀ src, t.source = some src →
      Udp.Host.sendSource (facts.sendFacts ports boots t.req) t.req = some src)
    (allowed : RetainedSendAllowed (facts.sendFacts ports boots t.req) t (.refused r)) :
    RetainedEventProjects
      (.retainedRefuse (facts.sendFacts ports boots t.req) t.req t.source t.ended r) := by
  cases reported : t.source with
  | none =>
    simpa only [RetainedEventProjects, RetainedSendAllowed, reported, committedReq, Udp.Host.SendAllowed] using allowed
  | some src =>
    cases named : t.req.source with
    | some a =>
      have equal : a = src := by simpa only [Udp.Host.sendSource, named, Option.some.injEq] using chosen src reported
      exact retainedRefuse_explicit_projects reported (named.trans (congrArg some equal)) allowed
    | none =>
      obtain ⟨addresses, _, _, unicast, sound, _, _, sends⟩ := coherent
      obtain ⟨hosts, _, _, _, _, _, _, _, answer, _⟩ := sends ports boots t.req
      have picked : (facts.sendFacts ports boots t.req).chosenSource = some src := by
        simpa only [Udp.Host.sendSource, named] using chosen src reported
      have held : src ∈ facts.hostAddresses := addresses ▸ (sound.2 _ _ src (answer.symm.trans picked)).1
      cases r with
      | doesNotFit => exact retainedRefuse_doesNotFit_projects reported allowed
      | sourceNotLocal =>
        obtain ⟨a, isSource, notOk⟩ := allowed
        rw [reported] at isSource
        obtain rfl : src = a := Option.some.inj isSource
        refine (notOk (.inl ⟨?_, unicast src held⟩)).elim
        cases t.ended <;> exact hosts.symm ▸ held
      | noSourceAddress =>
        have none := allowed.1
        rw [reported] at none
        cases none
      | familyMismatch =>
        obtain ⟨a, isSource, differs⟩ := allowed
        rw [reported] at isSource differs
        obtain rfl : src = a := Option.some.inj isSource
        refine ⟨src, ?_, differs⟩
        cases t.ended <;> simpa only [Udp.Host.sendSource, named, heldFacts] using picked
      | portNotSenders | bufferFull | optionsUnsupported =>
        rw [RetainedSendAllowed, reported] at allowed
        exact allowed

end UdpLayerTop
