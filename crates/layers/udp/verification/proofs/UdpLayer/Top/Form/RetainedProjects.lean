import UdpLayer.Top.Form.RetainedLaws
import UdpLayer.Lemmas.Sim.Prepare

/-! # Which steps of a retained run are steps of the configured run

`udpConfiguredForm` judges a queued send at the source `rfc/udp` picks now, `retainedUdpForm` at the
source reported when it was taken. They agree on every send while each queued datagram that fits has
a source the settings of now give it (`FittingSourcesSuit`). A step that changes no setting keeps
that; the one that installs new addresses has to be given it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_udp
open UdpLayerSim UdpLayerRfc Machines Machines.Calls

set_option autoImplicit false

namespace UdpLayerTop

/-- The source reported for the send `req` suits the settings `c`: 0.0.0.0, which `req` names under the
bootstrap permission, or an address of the host that `rfc/udp` picks for `req` now. -/
def SourceSuits (c : Cfg) (req : Udp.Host.SendRequest) (src : Udp.Host.Address) : Prop :=
  (req.source = some src ∧ src.isV4 = true ∧ src.zero = true) ∨
    (src ∈ hostAddressesOf c ∧ Udp.Host.sendSource (sendFactsOf c [] [] req) req = some src)

/-- Every queued send that fits under `c` has a reported source that suits `c`. A send that does not
fit is refused for its size, whatever its source. -/
def FittingSourcesSuit (c : Cfg) (sending : List Udp.Host.Taken) : Prop :=
  ∀ t ∈ sending, Udp.Host.SendFits (sendFactsOf c [] [] t.req) t.req →
    ∀ src, t.source = some src → SourceSuits c t.req src

/-- What a step that changes no setting tells of its event: a queued send refused for anything but its
size fits. `Udp::unsendable` checks the size first. -/
def RetainedUdpEvent.SizeFirst : RetainedUdpEvent → Prop
  | .refresh _ | .configured (.configure _) | .configured .grow
  | .configured (.refit _ _ _) => False
  | .retainedRefuse fNow req _ _ why => why = .doesNotFit ∨ Udp.Host.SendFits fNow req
  | _ => True

/-- The configured run reads the event alike whatever the send facts are: it neither takes a send nor
completes one on the retained source, and changes no setting. -/
def RetainedUdpEvent.Plain : RetainedUdpEvent → Prop
  | .configured (.pull (.base (.ordinary (.take _ _ _ _)))) => False
  | .configured (.pull _) => True
  | _ => False

theorem RetainedUdpEvent.Plain.sizeFirst {e : RetainedUdpEvent} (plain : e.Plain) : e.SizeFirst := by
  cases e with
  | configured e => cases e <;> trivial
  | _ => exact plain.elim

/-- Handing up an error owed to a socket: the pull, the error, and the next owed one taken up. -/
def RetainedUdpEvent.Report : RetainedUdpEvent → Prop
  | .configured (.pull (.reportPull _)) | .configured (.pull (.base .refill))
  | .configured (.pull (.base (.ordinary (.deliverError _)))) => True
  | _ => False

theorem RetainedUdpEvent.Report.plain {e : RetainedUdpEvent} (report : e.Report) : e.Plain := by
  unfold Report at report
  split at report <;> trivial

/-- No step. -/
theorem RetainedUdpEvent.went_none {facts₀ : Udp.Host.Facts} {c₀ : Cfg} {Holds : RetainedUdpEvent → Prop}
    (q : RunWithConfig) :
    Rfc.Runs (· = q) (RetainedUdpEvent.step facts₀ c₀) [] q ∧ ∀ e ∈ ([] : List RetainedUdpEvent), Holds e :=
  ⟨.nil rfl, by simp⟩

/-- One step, with what is told of its event. -/
theorem RetainedUdpEvent.went_one {facts₀ : Udp.Host.Facts} {c₀ : Cfg} {Holds : RetainedUdpEvent → Prop}
    {q q' : RunWithConfig} {e : RetainedUdpEvent} (step : RetainedUdpEvent.step facts₀ c₀ q e q')
    (told : Holds e) :
    Rfc.Runs (· = q) (RetainedUdpEvent.step facts₀ c₀) [e] q' ∧ ∀ e' ∈ [e], Holds e' :=
  ⟨by simpa using Rfc.Runs.snoc (init := (· = q)) (.nil rfl) step, by simpa using told⟩

/-- A run, then the steps `es` from its state. -/
theorem RetainedUdpEvent.went_after {facts₀ : Udp.Host.Facts} {c₀ : Cfg} {init : RunWithConfig → Prop}
    {l es : List RetainedUdpEvent} {q q' : RunWithConfig}
    (run : Rfc.Runs init (RetainedUdpEvent.step facts₀ c₀) l q)
    (went : Rfc.Runs (· = q) (RetainedUdpEvent.step facts₀ c₀) es q') :
    Rfc.Runs init (RetainedUdpEvent.step facts₀ c₀) (l ++ es) q' := by
  induction went with
  | nil start => subst start; simpa using run
  | snoc _ step ih => rw [← List.append_assoc]; exact .snoc ih step

/-- The steps `es`, then the steps `es'`. -/
theorem RetainedUdpEvent.went_append {facts₀ : Udp.Host.Facts} {c₀ : Cfg} {Holds : RetainedUdpEvent → Prop}
    {q q₁ q' : RunWithConfig} {es es' : List RetainedUdpEvent}
    (first : Rfc.Runs (· = q) (RetainedUdpEvent.step facts₀ c₀) es q₁ ∧ ∀ e ∈ es, Holds e)
    (rest : Rfc.Runs (· = q₁) (RetainedUdpEvent.step facts₀ c₀) es' q' ∧ ∀ e ∈ es', Holds e) :
    Rfc.Runs (· = q) (RetainedUdpEvent.step facts₀ c₀) (es ++ es') q' ∧ ∀ e ∈ es ++ es', Holds e := by
  exact ⟨went_after first.1 rest.1, fun e inside => (List.mem_append.mp inside).elim (first.2 e) (rest.2 e)⟩

/-- Steps on whose events the configured run does not look at the send facts refuse nothing. -/
theorem RetainedUdpEvent.went_plain {facts₀ : Udp.Host.Facts} {c₀ : Cfg} {q q' : RunWithConfig}
    {es : List RetainedUdpEvent}
    (went : Rfc.Runs (· = q) (RetainedUdpEvent.step facts₀ c₀) es q' ∧ ∀ e ∈ es, e.Plain) :
    Rfc.Runs (· = q) (RetainedUdpEvent.step facts₀ c₀) es q' ∧ ∀ e ∈ es, e.SizeFirst :=
  went.imp_right fun plain e inside => (plain e inside).sizeFirst

theorem FittingSourcesSuit.sublist {c : Cfg} {before after : List Udp.Host.Taken}
    (suits : FittingSourcesSuit c before)
    (sub : ∀ t ∈ after, ∃ t' ∈ before, t'.req = t.req ∧ t'.source = t.source) :
    FittingSourcesSuit c after := by
  intro t mem fits src reported
  obtain ⟨t', mem', req, source⟩ := sub t mem
  exact req ▸ suits t' mem' (req ▸ fits) src (source.trans reported)

/-- The source `c` picks is not the zero address. -/
theorem chosenSource_not_zero {c : Cfg} {req : Udp.Host.SendRequest} {src : Udp.Host.Address}
    (chosen : (sendFactsOf c [] [] req).chosenSource = some src) : src.zero = false := by
  simp only [sendFactsOf] at chosen
  split at chosen <;> split at chosen <;> cases chosen
  · exact hostAddr4_not_zero ‹_›
  · exact hostAddr6_not_zero ‹_›

/-- The source `c` picks is not a group's address. -/
theorem chosenSource_not_group {c : Cfg} (ok_ : CfgOk c) {req : Udp.Host.SendRequest}
    {src : Udp.Host.Address} (chosen : (sendFactsOf c [] [] req).chosenSource = some src) :
    src.groupAddress = false := by
  simp only [sendFactsOf] at chosen
  split at chosen <;> split at chosen <;> cases chosen
  · exact hostAddr4_not_group (ok_.s4_not_group ‹_›)
  · exact hostAddr6_not_group (ok_.s6_not_group ‹_›)

/-- A send that may go now is reported with a source that suits the settings of now. -/
theorem sourceSuits_of_sent {c : Cfg} {ports boots : List Udp.Host.ReceivePort}
    {req : Udp.Host.SendRequest} {src : Udp.Host.Address} {out : Udp.Host.IpSend}
    (allowed : Udp.Host.SendAllowed (sendFactsOf c ports boots req) req (.sent out (some src))) :
    SourceSuits c req src := by
  obtain ⟨used, _, _, _, _, _, _, _, _, picked, reported, valid, _⟩ := allowed
  obtain rfl := reported src rfl
  rcases valid with ⟨held, _⟩ | initial
  · exact .inr ⟨held, picked⟩
  · simp only [Udp.Host.InitializationSend, Bool.and_eq_true] at initial
    obtain ⟨⟨⟨_, v4⟩, zero⟩, _⟩ := initial
    cases named : req.source with
    | some a =>
      simp only [Udp.Host.sendSource, named] at picked
      exact .inl ⟨named.trans picked, v4, zero⟩
    | none =>
      simp only [Udp.Host.sendSource, named] at picked
      rw [chosenSource_not_zero (c := c) (req := req) picked] at zero
      cases zero

/-- A queued send's completion is judged alike by both runs when its source suits the settings. -/
theorem retainedEvent_projects_of_suits {c : Cfg} (ok_ : CfgOk c) {ports boots : List Udp.Host.ReceivePort}
    {t : Udp.Host.Taken}
    (suits : Udp.Host.SendFits (sendFactsOf c [] [] t.req) t.req →
      ∀ src, t.source = some src → SourceSuits c t.req src) :
    (∀ src out, t.source = some src → t.ended = false →
      RetainedSendAllowed (sendFactsOf c ports boots t.req) t (.sent out (some src)) →
      RetainedEventProjects (.retainedSend (sendFactsOf c ports boots t.req) t.req src out)) ∧
    (∀ why, (why = .doesNotFit ∨ Udp.Host.SendFits (sendFactsOf c ports boots t.req) t.req) →
      RetainedSendAllowed (sendFactsOf c ports boots t.req) t (.refused why) →
      RetainedEventProjects
        (.retainedRefuse (sendFactsOf c ports boots t.req) t.req t.source t.ended why)) := by
  have either : ∀ {src}, SourceSuits c t.req src → t.req.source = some src ∨
      (t.req.source = none ∧ (sendFactsOf c [] [] t.req).chosenSource = some src ∧
        src ∈ hostAddressesOf c) := by
    rintro src (⟨named, _⟩ | ⟨held, picked⟩)
    · exact .inl named
    · cases named : t.req.source with
      | some a =>
        simp only [Udp.Host.sendSource, named] at picked
        exact .inl picked
      | none =>
        simp only [Udp.Host.sendSource, named] at picked
        exact .inr ⟨rfl, picked, held⟩
  refine ⟨fun src out reported live allowed => ?_, fun why sizeFirst allowed => ?_⟩
  · have fits : Udp.Host.SendFits (sendFactsOf c [] [] t.req) t.req := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, fits, _⟩ := allowed
      rw [live] at fits
      exact (sendFits_committedReq _ t.req t.source).mp fits
    exact retainedSend_projects_of_compatible reported live allowed
      ((either (suits fits src reported)).imp id fun implicit => ⟨implicit.1, implicit.2.1⟩)
  · cases reported : t.source with
    | none =>
      simp only [RetainedSendAllowed, reported, committedReq] at allowed
      exact allowed
    | some src =>
      rcases sizeFirst with rfl | fits
      · exact (retainedSendAllowed_agrees_with_existing_on_compatible reported).1.mp allowed
      · rcases either (suits fits src reported) with named | ⟨none, chosen, held⟩
        · exact retainedRefuse_explicit_projects reported named allowed
        · have picksNow : Udp.Host.sendSource (heldFacts (sendFactsOf c ports boots t.req) t.ended)
              t.req = some src := by
            simp only [Udp.Host.sendSource, none]
            cases t.ended <;> exact chosen
          simp only [RetainedSendAllowed, reported, committedReq] at allowed
          cases why with
          | sourceNotLocal =>
            obtain ⟨a, named, refused⟩ := allowed
            obtain rfl := Option.some.inj named
            exact (refused (.inl ⟨by cases t.ended <;> exact held,
              chosenSource_not_group ok_ chosen, chosenSource_not_zero chosen⟩)).elim
          | noSourceAddress => cases allowed.1
          | familyMismatch =>
            obtain ⟨a, picked, family⟩ := allowed
            exact ⟨a, by rw [picksNow]; exact picked, family⟩
          | doesNotFit | portNotSenders | bufferFull | optionsUnsupported => exact allowed

/-- Queuing an owed report takes one send off the queue and adds none. -/
theorem _root_.Udp.Host.QueueResolutionError.sending_subset {run next : Udp.Host.Run}
    {pending left : List Udp.Host.PendingSend}
    (queued : Udp.Host.QueueResolutionError run pending next left) :
    ∀ t ∈ next.sending, t ∈ run.sending := by
  cases queued with
  | queue packet front back _ _ _ pending =>
    intro t inside
    rw [pending]
    exact List.map_subset _ (by intro x; simp; tauto) inside

/-- **A step of the retained run that changes no setting is a step of the configured run**, and leaves
the queued sends' sources suited to the settings, when they were suited before it. -/
theorem RetainedUdpEvent.step_projects {facts₀ : Udp.Host.Facts} {c₀ : Cfg}
    {before after : RunWithConfig} {ev : RetainedUdpEvent}
    (base : ev.Plain ∨ facts₀.sendFacts = sendFactsOf c₀)
    (ok_ : CfgOk (cfgWithLive c₀ before.live))
    (suits : FittingSourcesSuit (cfgWithLive c₀ before.live) before.res.udp.sending)
    (step : RetainedUdpEvent.step facts₀ c₀ before ev after) (sizeFirst : ev.SizeFirst) :
    RetainedEventProjects ev ∧ after.live = before.live ∧
      FittingSourcesSuit (cfgWithLive c₀ after.live) after.res.udp.sending := by
  cases ev with
  | refresh _ => exact sizeFirst.elim
  | retainedSend fNow req src out =>
    obtain ⟨live, agrees, _, now, earlier, packet, later, split, sent, open_, _, allowed, _, next⟩ := step
    obtain rfl : packet.request = req := congrArg Prod.fst sent
    have source : packet.taken.source = some src := congrArg Prod.snd sent
    have mem : packet.taken ∈ before.res.udp.sending := by
      rw [← agrees, split]; exact List.mem_map_of_mem (by simp)
    rw [effectiveConfigFacts_sendFacts before.live (base.resolve_left id)] at now; subst now
    refine ⟨(retainedEvent_projects_of_suits ok_ (t := packet.taken) (suits _ mem)).1 src out source open_
      allowed, live, ?_⟩
    rw [live, next]
    refine suits.sublist fun t inside => ⟨t, ?_, rfl, rfl⟩
    rw [← agrees, split]
    exact List.map_subset _ (by intro x; simp; tauto) inside
  | retainedRefuse fNow req rep ended why =>
    obtain ⟨live, agrees, _, now, earlier, packet, later, split, sent, done, _, allowed, _, next⟩ := step
    obtain rfl : packet.request = req := congrArg Prod.fst sent
    obtain rfl : packet.reportedSource = rep := congrArg Prod.snd sent
    subst done
    have mem : packet.taken ∈ before.res.udp.sending := by
      rw [← agrees, split]; exact List.mem_map_of_mem (by simp)
    rw [effectiveConfigFacts_sendFacts before.live (base.resolve_left id)] at now; subst now
    refine ⟨(retainedEvent_projects_of_suits ok_ (t := packet.taken) (suits _ mem)).2 why sizeFirst
      allowed, live, ?_⟩
    rw [live, next]
    refine suits.sublist fun t inside => ⟨t, ?_, rfl, rfl⟩
    rw [← agrees, split]
    exact List.map_subset _ (by intro x; simp; tauto) inside
  | configured ev =>
    refine ⟨trivial, ?_⟩
    cases ev with
    | configure _ | grow | refit _ _ _ => exact sizeFirst.elim
    | pull ev =>
      cases ev with
      | reportPull _ => obtain rfl : after = before := step; exact ⟨rfl, suits⟩
      | base ev =>
        obtain ⟨live, agrees, agreesAfter, step⟩ := step
        refine ⟨live, ?_⟩
        rw [live]
        have kept : ∀ {sending}, (∀ t ∈ sending, ∃ t' ∈ before.res.udp.sending,
            t'.req = t.req ∧ t'.source = t.source) →
            after.res.udp.sending = sending →
            FittingSourcesSuit (cfgWithLive c₀ before.live) after.res.udp.sending :=
          fun sub left => left ▸ suits.sublist sub
        cases ev with
        | notice input =>
          refine kept (sending := before.res.udp.sending) (fun t inside => ⟨t, inside, rfl, rfl⟩) ?_
          exact congrArg _ step.1
        | refill =>
          exact kept (fun t inside => ⟨t, step.sending_subset t inside, rfl, rfl⟩) rfl
        | ordinary e =>
          obtain ⟨factual, run, _⟩ := step
          cases e with
          | step e r =>
            refine kept (fun t inside => ?_) (Udp.Host.runStep_step_iff.1 run).sending
            obtain ⟨t', inside', rfl⟩ := List.mem_map.mp inside
            exact ⟨t', inside', rfl, rfl⟩
          | bound _ _ _ _ _ _ _ =>
            exact kept (fun t inside => ⟨t, inside, rfl, rfl⟩) (Udp.Host.runStep_bound_iff.1 run).sending
          | take f req rep slot =>
            obtain ⟨⟨out, allowed⟩, _, _, sending, _⟩ := run
            obtain rfl : f = _ := factual
            rw [effectiveConfigFacts_sendFacts before.live (base.resolve_left id)] at allowed
            rw [sending]
            intro t inside fits src reported
            rcases List.mem_append.mp inside with old | new
            · exact suits t old fits src reported
            · obtain rfl := List.mem_singleton.mp new
              obtain rfl : rep = some src := reported
              exact sourceSuits_of_sent allowed
          | send _ _ _ _ | failSend _ _ _ _ | failEnded _ _ _ _ =>
            obtain ⟨⟨front, _, back, split, left⟩, _⟩ := run
            refine kept (fun t inside => ⟨t, ?_, rfl, rfl⟩) left
            rw [split]
            simp only [List.mem_append, List.mem_cons] at inside ⊢
            tauto
          | takeError _ => exact kept (fun t inside => ⟨t, inside, rfl, rfl⟩) run.2.2.1
          | deliverError _ => exact kept (fun t inside => ⟨t, inside, rfl, rfl⟩) run.2.2.1
          | upperRefusal =>
            exact kept (fun t inside => ⟨t, inside, rfl, rfl⟩) (congrArg Udp.Host.Run.sending run)

/-- **Steps of the retained run that change no setting are steps of the configured run**
(`step_projects`, one after another). -/
theorem RetainedUdpEvent.went_projects {facts₀ : Udp.Host.Facts} {c₀ : Cfg}
    {q q' : RunWithConfig} {es : List RetainedUdpEvent}
    (base : (∀ e ∈ es, e.Plain) ∨ facts₀.sendFacts = sendFactsOf c₀)
    (ok_ : CfgOk (cfgWithLive c₀ q.live))
    (suits : FittingSourcesSuit (cfgWithLive c₀ q.live) q.res.udp.sending)
    (went : Rfc.Runs (· = q) (RetainedUdpEvent.step facts₀ c₀) es q' ∧ ∀ e ∈ es, e.SizeFirst) :
    (∀ e ∈ es, RetainedEventProjects e) ∧ q'.live = q.live ∧
      FittingSourcesSuit (cfgWithLive c₀ q'.live) q'.res.udp.sending := by
  obtain ⟨run, sizeFirst⟩ := went
  induction run with
  | nil start => subst start; exact ⟨by simp, rfl, suits⟩
  | snoc _ step before =>
    obtain ⟨projects, live, suits⟩ := before
      (base.imp_left fun plain e inside => plain e (List.mem_append_left _ inside))
      fun e inside => sizeFirst e (List.mem_append_left _ inside)
    obtain ⟨last, live', suits'⟩ :=
      step_projects (base.imp_left fun plain => plain _ (by simp)) (live ▸ ok_) suits step (sizeFirst _ (by simp))
    refine ⟨fun e inside => ?_, live'.trans live, suits'⟩
    rcases List.mem_append.mp inside with old | new
    · exact projects e old
    · obtain rfl := List.mem_singleton.mp new
      exact last

/-- Handing up errors queues no send. -/
theorem RetainedUdpEvent.went_reports {facts₀ : Udp.Host.Facts} {c₀ : Cfg} {q q' : RunWithConfig}
    {es : List RetainedUdpEvent}
    (went : Rfc.Runs (· = q) (RetainedUdpEvent.step facts₀ c₀) es q' ∧ ∀ e ∈ es, e.Report) :
    ∀ sent ∈ q'.res.udp.sending, sent ∈ q.res.udp.sending := by
  obtain ⟨run, reports⟩ := went
  induction run with
  | nil start => subst start; exact fun _ inside => inside
  | @snoc _ before after e _ step ih =>
    have first := ih fun e inside => reports e (List.mem_append_left _ inside)
    have report := reports e (by simp)
    unfold Report at report
    split at report
    · obtain rfl : after = before := step; exact first
    · exact fun sent inside => first sent (step.2.2.2.sending_subset sent inside)
    · obtain ⟨_, _, _, _, run, _⟩ := step
      exact fun sent inside => first sent (run.2.2.1 ▸ inside)
    · exact report.elim

/-- A configured log followed by the retained steps `es`, when those are steps of the configured run. -/
theorem RetainedUdpEvent.went_toConfigured {facts₀ : Udp.Host.Facts} {c₀ : Cfg}
    {start : RunWithConfig → Prop}
    {l : List UdpConfiguredEvent} {es : List RetainedUdpEvent} {q q' : RunWithConfig}
    (run : Rfc.Runs start (UdpConfiguredEvent.step facts₀ c₀) l q)
    (went : Rfc.Runs (· = q) (RetainedUdpEvent.step facts₀ c₀) es q')
    (projects : ∀ e ∈ es, RetainedEventProjects e) :
    Rfc.Runs start (UdpConfiguredEvent.step facts₀ c₀)
      (l ++ es.map RetainedUdpEvent.toConfigured) q' := by
  induction went with
  | nil start => subst start; simpa using run
  | snoc _ step ih =>
    rw [List.map_append, List.map_singleton, ← List.append_assoc]
    exact .snoc (ih fun e inside => projects e (List.mem_append_left _ inside))
      (retainedUdpEvent_step_toConfigured step (projects _ (by simp)))

#print axioms RetainedUdpEvent.went_reports
#print axioms RetainedUdpEvent.went_append
#print axioms RetainedUdpEvent.went_projects

end UdpLayerTop
