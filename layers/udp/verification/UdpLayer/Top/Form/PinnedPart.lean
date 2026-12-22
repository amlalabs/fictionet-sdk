import UdpLayer.Top.Form.ChosenSources
import UdpLayer.Top.Form.PullProjection

/-! # The form `udp_meets_rfc` is proved against is the part of `retainedUdpForm` that sets nothing

`Udp.Host.formWithResolution` is the form of `UdpLayerTop.udp_meets_rfc`. Its logs are logs of
`retainedUdpForm` as they are (`retained_of_pinned`), and a log of `retainedUdpForm` with no event
that sets settings reads back as one of its logs, over the same calls with the report pulls' own
answers left out (`pinned_of_retained`). So the added events allow nothing more until settings are
set. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_udp
open UdpLayerSim UdpLayerRfc Machines Machines.Calls

set_option autoImplicit false

namespace UdpLayerTop

/-- The event sets the settings the later events are judged under. -/
def RetainedUdpEvent.Sets : RetainedUdpEvent → Prop
  | .configured (.configure _) | .refresh _ => True
  | _ => False

/-- An event of the pinned form, as `retainedUdpForm` has it. -/
def RetainedUdpEvent.ofPinned (event : Udp.Host.ResolutionEvent Msg) : RetainedUdpEvent :=
  .configured (.pull (.base event))

theorem RetainedUdpEvent.ofPinned_sets (event : Udp.Host.ResolutionEvent Msg) : ¬ (ofPinned event).Sets := id

/-- The pull event an event that sets nothing is, once a send judged at the source reported for it
is read as `rfc/udp`'s. -/
def RetainedUdpEvent.toPull (event : RetainedUdpEvent) : Option UdpPullEvent :=
  match event.toConfigured with
  | .pull e => some e
  | .configure _ => none

/-- The log of the pinned form in a log of `retainedUdpForm`. -/
def pinnedLog (log : List RetainedUdpEvent) : List (Udp.Host.ResolutionEvent Msg) :=
  udpPullLog (log.filterMap RetainedUdpEvent.toPull)

theorem pinnedLog_ofPinned (log : List (Udp.Host.ResolutionEvent Msg)) :
    pinnedLog (log.map .ofPinned) = log := by
  induction log with
  | nil => rfl
  | cons e rest ih => exact congrArg (e :: ·) ih

/-- A log of the pinned form is one of `retainedUdpForm`, over the same history. -/
theorem retained_of_pinned {facts : Udp.Host.Facts} (c₀ : Cfg)
    {log : List (Udp.Host.ResolutionEvent Msg)} {history : List UdpBaseHistoryItem}
    (kept : Kept (Udp.Host.formWithResolution Msg facts) Udp.Host.udpResolutionReading log history) :
    Kept (retainedUdpForm facts c₀) udpPullReading (log.map .ofPinned) (history.map liftUdpHistory) := by
  obtain ⟨q, run⟩ := kept.allowed
  have coherent : facts.Coherent := by
    clear kept
    induction run with
    | nil start => exact start.1
    | snoc _ _ ih => exact ih
  have start : (Udp.Host.formWithResolution Msg facts).Allowed [] := ⟨_, .nil ⟨coherent, rfl⟩⟩
  have pull := kept_append_udp_base (log := []) (history := [])
    ⟨start, rfl, rfl, .nil, .nil⟩ ⟨start, rfl, rfl, .nil, .nil⟩ (events := log) (step := history) kept
  have read : udpPullLog ([] ++ log.map .base) = log := udpPullLog_map_base log
  have configured := udpConfiguredForm_lift_pull (c₀ := c₀) (by rw [read]; exact run) pull
  have retained := (udpConfiguredForm_lift_retained configured.1 configured.2).2
  rw [List.nil_append, List.nil_append, List.map_map, List.map_map] at retained
  exact retained

/-- What a run that set nothing keeps: the settings it started with, the chosen sources, and that
each of its events is one of `udpConfiguredForm`. -/
private structure Unset (facts : Udp.Host.Facts) (log : List RetainedUdpEvent) (q : RunWithConfig) : Prop where
  coherent : facts.Coherent
  live : q.live = none
  chosen : SourcesChosen facts q.res.udp
  projects : ∀ event ∈ log, RetainedEventProjects event

private theorem unset_of_run {facts : Udp.Host.Facts} {c₀ : Cfg} {log : List RetainedUdpEvent}
    {q : RunWithConfig}
    (run : Rfc.Runs (udpConfiguredInit facts) (RetainedUdpEvent.step facts c₀) log q)
    (none : ∀ event ∈ log, ¬ event.Sets) : Unset facts log q := by
  induction run with
  | nil start =>
    obtain ⟨coherent, rfl⟩ := start
    exact ⟨coherent, rfl, fun _ member => (List.not_mem_nil member).elim, fun _ member => (List.not_mem_nil member).elim⟩
  | @snoc log before after event _ step ih =>
    have was := ih fun e member => none e (List.mem_append_left _ member)
    have sets := none event (List.mem_append_right _ List.mem_cons_self)
    have extend (now : RetainedEventProjects event) : ∀ e ∈ log ++ [event], RetainedEventProjects e :=
      fun e member => (List.mem_append.mp member).elim (was.projects e)
        fun last => List.mem_singleton.mp last ▸ now
    cases event with
    | refresh _ => exact (sets trivial).elim
    | configured e =>
      cases e with
      | configure _ => exact (sets trivial).elim
      | pull e =>
        cases e with
        | reportPull _ => obtain rfl : after = before := step; exact { was with projects := extend trivial }
        | base e =>
          obtain ⟨live, step⟩ := step
          rw [was.live] at live step
          exact ⟨was.coherent, live, sourcesChosen_step was.coherent was.chosen step, extend trivial⟩
    | retainedSend fNow req src out =>
      obtain ⟨live, agrees, _, facts', earlier, packet, later, pending, key, going, _, allowed, _, udp⟩ := step
      rw [was.live] at live facts'
      have sending : before.res.udp.sending =
          earlier.map Udp.Host.PendingSend.taken ++ packet.taken :: later.map Udp.Host.PendingSend.taken := by
        rw [← agrees, pending, List.map_append, List.map_cons]
      obtain ⟨rfl, reported⟩ : packet.request = req ∧ packet.reportedSource = some src := Prod.mk.inj key
      refine ⟨was.coherent, live, was.chosen.of_subset fun t member => ?_, extend ?_⟩
      · rw [udp] at member
        dsimp only at member
        rw [List.map_append] at member
        rw [sending]
        exact mem_of_removed member
      · refine retainedSend_projects_of_chosen (t := packet.taken) reported going ?_ allowed
        rw [show fNow = _ from facts']
        exact was.chosen packet.taken (by rw [sending]; exact List.mem_append_right _ List.mem_cons_self) src reported _ _
    | retainedRefuse fNow req rep ended r =>
      obtain ⟨live, agrees, _, facts', earlier, packet, later, pending, key, going, _, allowed, _, udp⟩ := step
      rw [was.live] at live facts'
      have sending : before.res.udp.sending =
          earlier.map Udp.Host.PendingSend.taken ++ packet.taken :: later.map Udp.Host.PendingSend.taken := by
        rw [← agrees, pending, List.map_append, List.map_cons]
      obtain ⟨rfl, rfl⟩ : packet.request = req ∧ packet.reportedSource = rep := Prod.mk.inj key
      subst going facts'
      refine ⟨was.coherent, live, was.chosen.of_subset fun t member => ?_, extend ?_⟩
      · rw [udp] at member
        dsimp only at member
        rw [List.map_append] at member
        rw [sending]
        exact mem_of_removed member
      · exact retainedRefuse_projects_of_chosen (t := packet.taken) was.coherent
          (fun src reported => was.chosen packet.taken
            (by rw [sending]; exact List.mem_append_right _ List.mem_cons_self) src reported _ _) allowed

/-- A run of `udpConfiguredForm` over pull events is a run of the pinned form over theirs, and the
settings stay the first ones. -/
private theorem pinned_run {facts : Udp.Host.Facts} {c₀ : Cfg} (log : List UdpPullEvent) (q : RunWithConfig)
    (run : Rfc.Runs (udpConfiguredInit facts) (UdpConfiguredEvent.step facts c₀) (log.map .pull) q) :
    q.live = none ∧ (Udp.Host.formWithResolution Msg facts).Allowed (udpPullLog log) ∧
      Rfc.Runs (fun st : Udp.Host.RunWithResolution => facts.Coherent ∧ st = { udp := { host := { ports := [] } } })
        (Udp.Host.ResolutionEvent.step (Message := Msg) facts) (udpPullLog log) q.res := by
  suffices claim : q.live = none ∧
      Rfc.Runs (fun st : Udp.Host.RunWithResolution => facts.Coherent ∧ st = { udp := { host := { ports := [] } } })
        (Udp.Host.ResolutionEvent.step (Message := Msg) facts) (udpPullLog log) q.res from
    ⟨claim.1, ⟨_, claim.2⟩, claim.2⟩
  generalize whole : log.map UdpConfiguredEvent.pull = events at run
  induction run generalizing log with
  | nil start =>
    obtain rfl : log = [] := List.map_eq_nil_iff.mp whole
    obtain ⟨coherent, rfl⟩ := start
    exact ⟨rfl, .nil ⟨coherent, rfl⟩⟩
  | snoc _ step ih =>
    obtain ⟨old, last, rfl, front, back⟩ := List.map_eq_append_iff.mp whole
    obtain ⟨e, rfl, rfl⟩ := List.map_eq_singleton_iff.mp back
    obtain ⟨live, run⟩ := ih old front
    rw [udpPullLog_append]
    cases e with
    | reportPull _ =>
      obtain rfl := step
      exact ⟨live, by simpa only [udpPullLog, List.filterMap_cons, List.filterMap_nil, List.append_nil] using run⟩
    | base e =>
      obtain ⟨kept, step⟩ := step
      rw [live] at kept step
      exact ⟨kept, .snoc run step⟩

private theorem toConfigured_eq_pull {log : List RetainedUdpEvent} (none : ∀ event ∈ log, ¬ event.Sets) :
    log.map RetainedUdpEvent.toConfigured = (log.filterMap RetainedUdpEvent.toPull).map .pull := by
  induction log with
  | nil => rfl
  | cons event rest ih =>
    have tail := ih fun e member => none e (List.mem_cons_of_mem _ member)
    have here := none event List.mem_cons_self
    rw [List.map_cons, tail]
    cases event with
    | refresh _ => exact (here trivial).elim
    | configured e => cases e with | configure _ => exact (here trivial).elim | pull _ => rfl
    | retainedSend | retainedRefuse => rfl

/-- A log of `retainedUdpForm` with no event that sets settings is one of the pinned form, over the
history without the report pulls' own answers. -/
theorem pinned_of_retained {facts : Udp.Host.Facts} {c₀ : Cfg} {log : List RetainedUdpEvent}
    {history : List UdpPullHistoryItem}
    (kept : Kept (retainedUdpForm facts c₀) udpPullReading log history)
    (none : ∀ event ∈ log, ¬ event.Sets) :
    Kept (Udp.Host.formWithResolution Msg facts) Udp.Host.udpResolutionReading (pinnedLog log)
      (projectUdpHistory history) := by
  obtain ⟨q, run⟩ := kept.allowed
  have configured := retainedUdpForm_project_to_configured run kept (unset_of_run run none).projects
  rw [toConfigured_eq_pull none] at configured
  obtain ⟨run, kept⟩ := configured
  refine kept_project_udp_pull ⟨(pinned_run _ q run).2.1, ?_, ?_, ?_, ?_⟩
  · rw [← kept.below]
    exact (flatMap_map_of_eq (udpPullForm facts).below _ UdpConfiguredEvent.pull (fun _ => rfl) _).symm
  · rw [← kept.above]
    exact (flatMap_map_of_eq (udpPullForm facts).above _ UdpConfiguredEvent.pull (fun _ => rfl) _).symm
  · have up := kept.up
    change List.Forall₂ udpPullReading.up (ups history) (List.flatMap _ _) at up
    rwa [flatMap_map_of_eq (udpPullForm facts).up _ UdpConfiguredEvent.pull (fun _ => rfl)] at up
  · have down := kept.down
    change List.Forall₂ udpPullReading.down (downs history) (List.flatMap _ _) at down
    rwa [flatMap_map_of_eq (udpPullForm facts).down _ UdpConfiguredEvent.pull (fun _ => rfl)] at down

/-- The pinned form is exactly the part of `retainedUdpForm` made of its own events. -/
theorem pinned_iff_retained {facts : Udp.Host.Facts} (c₀ : Cfg)
    {log : List (Udp.Host.ResolutionEvent Msg)} {history : List UdpBaseHistoryItem} :
    Kept (Udp.Host.formWithResolution Msg facts) Udp.Host.udpResolutionReading log history ↔
      Kept (retainedUdpForm facts c₀) udpPullReading (log.map .ofPinned) (history.map liftUdpHistory) := by
  refine ⟨retained_of_pinned c₀, fun kept => ?_⟩
  have back := pinned_of_retained kept fun event member => by
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp member
    exact RetainedUdpEvent.ofPinned_sets e
  rwa [pinnedLog_ofPinned, projectUdpHistory_lift] at back

end UdpLayerTop
