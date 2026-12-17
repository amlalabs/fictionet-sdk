import StackProofs.Top.Glue.PollUdpRetainedSourceModel

/-! Additive retained-source UDP transition semantics (`RetainedUdpEvent`,
`RetainedUdpEvent.step`, `retainedUdpForm`) over unchanged `RunWithConfig`,
boundary types, and `udpPullReading`, with lossless lift from
`udpConfiguredForm`, non-transmission laws for withdrawn ordinary sources,
and exact compatible / unchanged-source projection back to `udpConfiguredForm`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

section RetainedUdpForm

/-- Additive retained-source UDP events extending `UdpConfiguredEvent` without
modifying `RfcFormUdp` or `udpConfiguredForm`:
- `configured`: any existing `UdpConfiguredEvent`,
- `refresh`: source-refresh update to live configuration `live` preserving
  queued requests, selected sources, payloads, and FIFO positions without
  requiring `QueueSourcesCompatible`, empty queues, or unchanged defaults,
- `retainedSend`: dequeuing and sending a queued datagram under
  `RetainedSendAllowed` from its committed historical source,
- `retainedRefuse`: dequeuing and refusing a queued datagram under
  `RetainedSendAllowed` (including `SourceNotLocal` for withdrawn implicit
  sends and `DoesNotFit` for true size failure). -/
inductive RetainedUdpEvent where
  | configured (event : UdpConfiguredEvent)
  | refresh (live : UdpLiveCfg)
  | retainedSend (fNow : Udp.Host.SendFacts) (req : Udp.Host.SendRequest)
      (src : Udp.Host.Address) (out : Udp.Host.IpSend)
  | retainedRefuse (fNow : Udp.Host.SendFacts) (req : Udp.Host.SendRequest)
      (rep : Option Udp.Host.Address) (ended : Bool) (reason : Udp.Host.SendRefusal)

/-- One step of `RetainedUdpEvent` over `RunWithConfig`. -/
def RetainedUdpEvent.step (facts₀ : Udp.Host.Facts) (c₀ : Cfg) (before : RunWithConfig)
    (ev : RetainedUdpEvent) (after : RunWithConfig) : Prop :=
  match ev with
  | .configured e => UdpConfiguredEvent.step facts₀ c₀ before e after
  | .refresh lv => after = { before with live := some lv }
  | .retainedSend fNow req src out =>
      after.live = before.live ∧
      before.res.agrees ∧ after.res.agrees ∧
      fNow = (effectiveConfigFacts facts₀ c₀ before.live).sendFacts
        before.res.udp.host.ports before.res.udp.host.bootstrap req ∧
      ∃ earlier packet later,
        before.res.pending = earlier ++ packet :: later ∧
        packet.requestAndSource = (req, some src) ∧
        packet.ended = false ∧
        packet.resolution.isFailed = false ∧
        RetainedSendAllowed fNow packet.taken (.sent out (some src)) ∧
        after.res.pending = earlier ++ later ∧
        after.res.udp =
          { before.res.udp with
            host := { before.res.udp.host with sent := before.res.udp.host.sent + 1 }
            sending := (earlier ++ later).map Udp.Host.PendingSend.taken }
  | .retainedRefuse fNow req rep ended reason =>
      after.live = before.live ∧
      before.res.agrees ∧ after.res.agrees ∧
      fNow = (effectiveConfigFacts facts₀ c₀ before.live).sendFacts
        before.res.udp.host.ports before.res.udp.host.bootstrap req ∧
      ∃ earlier packet later,
        before.res.pending = earlier ++ packet :: later ∧
        packet.requestAndSource = (req, rep) ∧
        packet.ended = ended ∧
        packet.resolution.isFailed = false ∧
        RetainedSendAllowed fNow packet.taken (.refused reason) ∧
        after.res.pending = earlier ++ later ∧
        after.res.udp =
          { before.res.udp with
            sending := (earlier ++ later).map Udp.Host.PendingSend.taken }

/-- Lower-boundary inputs consumed by a `RetainedUdpEvent`. -/
def RetainedUdpEvent.below (facts₀ : Udp.Host.Facts) (c₀ : Cfg) :
    RetainedUdpEvent → List (Sum (Udp.Host.FromIp Msg) Udp.Host.ResolutionInput)
  | .configured e => (udpConfiguredForm facts₀ c₀).below e
  | .refresh _ | .retainedSend .. | .retainedRefuse .. => []

/-- Upper-boundary calls consumed by a `RetainedUdpEvent`. -/
def RetainedUdpEvent.above (facts₀ : Udp.Host.Facts) (c₀ : Cfg) :
    RetainedUdpEvent → List (Sum Udp.Host.Call Unit)
  | .configured e => (udpConfiguredForm facts₀ c₀).above e
  | .refresh _ | .retainedSend .. | .retainedRefuse .. => []

/-- Upper-boundary results emitted by a `RetainedUdpEvent`. -/
def RetainedUdpEvent.up (facts₀ : Udp.Host.Facts) (c₀ : Cfg) :
    RetainedUdpEvent → List (Sum (Udp.Host.Up Msg) Bool)
  | .configured e => (udpConfiguredForm facts₀ c₀).up e
  | .refresh _ | .retainedSend .. => []
  | .retainedRefuse _ _ _ _ r => [.inl (.result (.send (.refused r)))]

/-- Lower-boundary IP sends emitted by a `RetainedUdpEvent`. -/
def RetainedUdpEvent.down (facts₀ : Udp.Host.Facts) (c₀ : Cfg) :
    RetainedUdpEvent → List Udp.Host.ToIp
  | .configured e => (udpConfiguredForm facts₀ c₀).down e
  | .refresh _ | .retainedRefuse .. => []
  | .retainedSend _ _ _ out => [.send out]

/-- Additive retained-source UDP `Rfc` with identical boundary types and
`udpPullReading` as `udpConfiguredForm`. -/
def retainedUdpForm (facts₀ : Udp.Host.Facts) (c₀ : Cfg) :
    Rfc RetainedUdpEvent (Sum (Udp.Host.FromIp Msg) Udp.Host.ResolutionInput)
      (Sum (Udp.Host.Up Msg) Bool) (Sum Udp.Host.Call Unit) Udp.Host.ToIp :=
  Rfc.ofSteps (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀)
    (fun q => q.res.pending = [] ∧ q.res.udp.errors = [])
    (RetainedUdpEvent.below facts₀ c₀) (RetainedUdpEvent.above facts₀ c₀)
    (RetainedUdpEvent.up facts₀ c₀) (RetainedUdpEvent.down facts₀ c₀)
    (fun _ => none)

end RetainedUdpForm

section SafetyAndBoundaryLaws

/-- Under `RetainedSendAllowed`, a queued send whose committed ordinary source
was withdrawn (`src.zero = false ∧ src ∉ fNow.hostAddresses`) can never be
transmitted with ANY IP packet or ANY reported source (neither from the
withdrawn address nor by reselecting another address). -/
theorem retainedSendAllowed_never_sends_withdrawn_any
    {fNow : Udp.Host.SendFacts} {t : Udp.Host.Taken} {src : Udp.Host.Address}
    (hRep : t.source = some src) (hZero : src.zero = false)
    (hLost : src ∉ fNow.hostAddresses) (out : Udp.Host.IpSend)
    (rep : Option Udp.Host.Address) :
    ¬ RetainedSendAllowed fNow t (.sent out rep) := by
  rintro ⟨s, _, _, _, _, _, _, _, _, hSendSrc, _, hSrcOk, _, _, _⟩
  rw [hRep] at hSendSrc
  simp only [committedReq, Udp.Host.sendSource, Option.some.injEq] at hSendSrc
  subst hSendSrc
  rcases hSrcOk with ⟨hMem, _, _⟩ | hInit
  · cases hE : t.ended <;> simp only [hE, heldFacts] at hMem <;> exact hLost hMem
  · simp [Udp.Host.InitializationSend, hZero] at hInit

/-- Under `RetainedSendAllowed`, a fitting queued send (`SendFits fNow t.req`)
can never be refused with `.doesNotFit`. -/
theorem retainedSendAllowed_forbids_doesNotFit_when_fits
    {fNow : Udp.Host.SendFacts} {t : Udp.Host.Taken}
    (hFits : Udp.Host.SendFits fNow t.req) :
    ¬ RetainedSendAllowed fNow t (.refused .doesNotFit) := by
  intro hRef
  cases hE : t.ended with
  | false =>
    rw [RetainedSendAllowed, hE] at hRef
    exact hRef ((sendFits_committedReq fNow t.req t.source).mpr hFits)
  | true =>
    rw [RetainedSendAllowed, hE] at hRef
    exact hRef ((sendFits_committedReq (heldFacts fNow true) t.req t.source).mpr hFits)

/-- No `.retainedSend` step can ever fire for a withdrawn nonzero ordinary
source (`src ∉ fNow.hostAddresses`). -/
theorem retainedUdpEvent_step_forbids_withdrawn_send
    {facts₀ : Udp.Host.Facts} {c₀ : Cfg} {before after : RunWithConfig}
    {fNow : Udp.Host.SendFacts} {req : Udp.Host.SendRequest}
    {src : Udp.Host.Address} {out : Udp.Host.IpSend}
    (hZero : src.zero = false) (hLost : src ∉ fNow.hostAddresses) :
    ¬ RetainedUdpEvent.step facts₀ c₀ before (.retainedSend fNow req src out) after := by
  rintro ⟨_, _, _, _, _, packet, _, _, hRS, _, _, hAllow, _, _⟩
  have hRep : packet.taken.source = some src := by
    have h2 := congrArg Prod.snd hRS
    simpa [Udp.Host.PendingSend.requestAndSource, Udp.Host.PendingSend.taken] using h2
  exact retainedSendAllowed_never_sends_withdrawn_any hRep hZero hLost out (some src) hAllow

end SafetyAndBoundaryLaws

section LiftAndProjection

private theorem flatMap_map_ret {α β γ : Type} (f : α → List γ) (g : β → List γ) (m : α → β)
    (h : ∀ e, g (m e) = f e) (l : List α) : (l.map m).flatMap g = l.flatMap f := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.flatMap_cons, h, ih]

/-- Lossless lift of any `udpConfiguredForm` run and `Kept` witness into
`retainedUdpForm` with identical boundary history `h`. -/
theorem udpConfiguredForm_lift_retained {facts₀ : Udp.Host.Facts} {c₀ : Cfg}
    {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem} {q : RunWithConfig}
    (hRun : Rfc.Runs (udpConfiguredInit facts₀) (UdpConfiguredEvent.step facts₀ c₀) l q)
    (hKept : Kept (udpConfiguredForm facts₀ c₀) udpPullReading l h) :
    Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀)
      (l.map RetainedUdpEvent.configured) q ∧
    Kept (retainedUdpForm facts₀ c₀) udpPullReading
      (l.map RetainedUdpEvent.configured) h := by
  have liftRun : ∀ (ls : List UdpConfiguredEvent) (st : RunWithConfig),
      Rfc.Runs (udpConfiguredInit facts₀) (UdpConfiguredEvent.step facts₀ c₀) ls st →
      Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀)
        (ls.map RetainedUdpEvent.configured) st := by
    intro ls st hr
    induction hr with
    | nil hinit => exact .nil hinit
    | snoc _ hstep ih =>
      rw [List.map_append, List.map_singleton]
      exact .snoc ih hstep
  have lifted := liftRun l q hRun
  refine ⟨lifted, ⟨_, lifted⟩, ?_, ?_, ?_, ?_⟩
  · rw [flatMap_map_ret (udpConfiguredForm facts₀ c₀).below _ RetainedUdpEvent.configured (fun _ => rfl)]
    exact hKept.below
  · rw [flatMap_map_ret (udpConfiguredForm facts₀ c₀).above _ RetainedUdpEvent.configured (fun _ => rfl)]
    exact hKept.above
  · change List.Forall₂ udpPullReading.up (ups h) ((l.map RetainedUdpEvent.configured).flatMap _)
    rw [flatMap_map_ret (udpConfiguredForm facts₀ c₀).up _ RetainedUdpEvent.configured (fun _ => rfl)]
    exact hKept.up
  · change List.Forall₂ udpPullReading.down (downs h) ((l.map RetainedUdpEvent.configured).flatMap _)
    rw [flatMap_map_ret (udpConfiguredForm facts₀ c₀).down _ RetainedUdpEvent.configured (fun _ => rfl)]
    exact hKept.down

/-- Appending `.refresh lv` updates `q.live` on unchanged boundary history `h`
without requiring `QueueSourcesCompatible`, empty queues, or unchanged defaults. -/
theorem retainedUdpForm_refresh_step {facts₀ : Udp.Host.Facts} {c₀ : Cfg}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem} {q : RunWithConfig}
    (lv : UdpLiveCfg)
    (hRun : Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀) l q)
    (hKept : Kept (retainedUdpForm facts₀ c₀) udpPullReading l h) :
    Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀)
      (l ++ [.refresh lv]) { q with live := some lv } ∧
    Kept (retainedUdpForm facts₀ c₀) udpPullReading (l ++ [.refresh lv]) h := by
  have run' := Rfc.Runs.snoc hRun (show RetainedUdpEvent.step facts₀ c₀ q (.refresh lv) _ from rfl)
  refine ⟨run', ⟨_, run'⟩, ?_, ?_, ?_, ?_⟩
  · rw [List.flatMap_append, List.flatMap_singleton,
      show (retainedUdpForm facts₀ c₀).below (.refresh lv) = [] from rfl, List.append_nil]
    exact hKept.below
  · rw [List.flatMap_append, List.flatMap_singleton,
      show (retainedUdpForm facts₀ c₀).above (.refresh lv) = [] from rfl, List.append_nil]
    exact hKept.above
  · change List.Forall₂ udpPullReading.up (ups h) ((l ++ [RetainedUdpEvent.refresh lv]).flatMap _)
    rw [List.flatMap_append, List.flatMap_singleton,
      show (retainedUdpForm facts₀ c₀).up (.refresh lv) = [] from rfl, List.append_nil]
    exact hKept.up
  · change List.Forall₂ udpPullReading.down (downs h) ((l ++ [RetainedUdpEvent.refresh lv]).flatMap _)
    rw [List.flatMap_append, List.flatMap_singleton,
      show (retainedUdpForm facts₀ c₀).down (.refresh lv) = [] from rfl, List.append_nil]
    exact hKept.down

/-- Project a `RetainedUdpEvent` down to an existing `UdpConfiguredEvent`. -/
def RetainedUdpEvent.toConfigured : RetainedUdpEvent → UdpConfiguredEvent
  | .configured e => e
  | .refresh lv => .configure lv
  | .retainedSend fNow req src out =>
      .pull (.base (.ordinary (.send fNow req (some src) out)))
  | .retainedRefuse fNow req rep ended r =>
      .pull (.base (.ordinary (refuseEv fNow req rep ended r)))

theorem RetainedUdpEvent.toConfigured_below (facts₀ : Udp.Host.Facts) (c₀ : Cfg)
    (ev : RetainedUdpEvent) :
    (udpConfiguredForm facts₀ c₀).below ev.toConfigured =
      (retainedUdpForm facts₀ c₀).below ev := by
  cases ev with
  | configured _ => rfl
  | refresh _ => rfl
  | retainedSend _ _ _ _ => rfl
  | retainedRefuse _ _ _ ended _ => cases ended <;> rfl

theorem RetainedUdpEvent.toConfigured_above (facts₀ : Udp.Host.Facts) (c₀ : Cfg)
    (ev : RetainedUdpEvent) :
    (udpConfiguredForm facts₀ c₀).above ev.toConfigured =
      (retainedUdpForm facts₀ c₀).above ev := by
  cases ev with
  | configured _ => rfl
  | refresh _ => rfl
  | retainedSend _ _ _ _ => rfl
  | retainedRefuse _ _ _ ended _ => cases ended <;> rfl

theorem RetainedUdpEvent.toConfigured_up (facts₀ : Udp.Host.Facts) (c₀ : Cfg)
    (ev : RetainedUdpEvent) :
    (udpConfiguredForm facts₀ c₀).up ev.toConfigured =
      (retainedUdpForm facts₀ c₀).up ev := by
  cases ev with
  | configured _ => rfl
  | refresh _ => rfl
  | retainedSend _ _ _ _ => rfl
  | retainedRefuse _ _ _ ended _ => cases ended <;> rfl

theorem RetainedUdpEvent.toConfigured_down (facts₀ : Udp.Host.Facts) (c₀ : Cfg)
    (ev : RetainedUdpEvent) :
    (udpConfiguredForm facts₀ c₀).down ev.toConfigured =
      (retainedUdpForm facts₀ c₀).down ev := by
  cases ev with
  | configured _ => rfl
  | refresh _ => rfl
  | retainedSend _ _ _ _ => rfl
  | retainedRefuse _ _ _ ended _ => cases ended <;> rfl

/-- Exact per-event condition under which a `RetainedUdpEvent` projects
losslessly to an existing `UdpConfiguredEvent` step: automatic for
`.configured`, `.refresh`, every `.doesNotFit` refusal, every explicit-source
or bootstrap send/refusal, and every implicit send whose default matches its
committed source. -/
def RetainedEventProjects : RetainedUdpEvent → Prop
  | .configured _ => True
  | .refresh _ => True
  | .retainedSend fNow req src out =>
      Udp.Host.SendAllowed fNow req (.sent out (some src))
  | .retainedRefuse fNow req _ ended r =>
      Udp.Host.RefusalAllowed (heldFacts fNow ended) req r

/-- Every `.retainedSend` step whose request is compatible (explicit source, or
implicit source matching `fNow.chosenSource = some src`) satisfies
`RetainedEventProjects`. -/
theorem retainedSend_projects_of_compatible
    {fNow : Udp.Host.SendFacts} {t : Udp.Host.Taken} {src : Udp.Host.Address}
    {out : Udp.Host.IpSend}
    (hRep : t.source = some src) (hNotEnded : t.ended = false)
    (hAllow : RetainedSendAllowed fNow t (.sent out (some src)))
    (hCompat : t.req.source = some src ∨ (t.req.source = none ∧ fNow.chosenSource = some src)) :
    RetainedEventProjects (.retainedSend fNow t.req src out) := by
  have hAg := retainedSendAllowed_agrees_with_existing_on_compatible (fNow := fNow) hRep
  rcases hCompat with hExp | ⟨hNone, hCh⟩
  · have h := (hAg.2.1 hExp (.sent out (some src))).mp hAllow
    rw [hNotEnded] at h; exact h
  · have h := (hAg.2.2 hNone hCh out).mp hAllow
    rw [hNotEnded] at h; exact h

/-- Every `.retainedRefuse` with `.doesNotFit` unconditionally satisfies
`RetainedEventProjects`, regardless of source status or drift. -/
theorem retainedRefuse_doesNotFit_projects
    {fNow : Udp.Host.SendFacts} {t : Udp.Host.Taken} {src : Udp.Host.Address}
    (hRep : t.source = some src)
    (hAllow : RetainedSendAllowed fNow t (.refused .doesNotFit)) :
    RetainedEventProjects (.retainedRefuse fNow t.req (some src) t.ended .doesNotFit) :=
  (retainedSendAllowed_agrees_with_existing_on_compatible (fNow := fNow) hRep).1.mp hAllow

/-- Every explicit-source `.retainedRefuse` (including withdrawn explicit
ordinary sends and bootstrap refusals) satisfies `RetainedEventProjects`. -/
theorem retainedRefuse_explicit_projects
    {fNow : Udp.Host.SendFacts} {t : Udp.Host.Taken} {src : Udp.Host.Address}
    {r : Udp.Host.SendRefusal}
    (hRep : t.source = some src) (hExp : t.req.source = some src)
    (hAllow : RetainedSendAllowed fNow t (.refused r)) :
    RetainedEventProjects (.retainedRefuse fNow t.req (some src) t.ended r) :=
  (retainedSendAllowed_agrees_with_existing_on_compatible (fNow := fNow) hRep).2.1 hExp (.refused r) |>.mp hAllow

/-- Single-step projection from `RetainedUdpEvent.step` to
`UdpConfiguredEvent.step` whenever `RetainedEventProjects ev` holds. -/
theorem retainedUdpEvent_step_toConfigured {facts₀ : Udp.Host.Facts} {c₀ : Cfg}
    {before after : RunWithConfig} {ev : RetainedUdpEvent}
    (hStep : RetainedUdpEvent.step facts₀ c₀ before ev after)
    (hProj : RetainedEventProjects ev) :
    UdpConfiguredEvent.step facts₀ c₀ before ev.toConfigured after := by
  cases ev with
  | configured _ => exact hStep
  | refresh _ => exact hStep
  | retainedSend fNow req src out =>
    obtain ⟨hLive, hAgB, hAgA, hFNow, earlier, packet, later, hPendB, hRS, hNotEnd, hNotFail, _, hPendA, hUdpA⟩ := hStep
    have hReq : packet.request = req := congrArg Prod.fst hRS
    have hSrc : packet.reportedSource = some src := congrArg Prod.snd hRS
    have hTakenEq : packet.taken = ⟨req, some src, false⟩ := by
      unfold Udp.Host.PendingSend.taken; rw [hReq, hSrc, hNotEnd]
    have hSendB : before.res.udp.sending =
        earlier.map Udp.Host.PendingSend.taken ++ ⟨req, some src, false⟩ :: later.map Udp.Host.PendingSend.taken := by
      rw [← hAgB, hPendB, List.map_append, List.map_cons, hTakenEq]
    have hRunStep : Udp.Host.RunStep (Message := Msg) before.res.udp
        (.send fNow req (some src) out) after.res.udp := by
      rw [hUdpA]
      exact Udp.Host.runStep_send_iff.mpr
        ⟨⟨earlier.map Udp.Host.PendingSend.taken, later.map Udp.Host.PendingSend.taken,
          hSendB, by simp [List.map_append]⟩, ⟨hProj, rfl⟩, rfl, rfl⟩
    refine ⟨hLive, hAgB, hAgA, hFNow, hRunStep,
      ⟨earlier, packet, later, hPendB, hRS, hNotEnd, hNotFail, hPendA⟩⟩
  | retainedRefuse fNow req rep ended r =>
    obtain ⟨hLive, hAgB, hAgA, hFNow, earlier, packet, later, hPendB, hRS, hEnd, hNotFail, _, hPendA, hUdpA⟩ := hStep
    have hReq : packet.request = req := congrArg Prod.fst hRS
    have hSrc : packet.reportedSource = rep := congrArg Prod.snd hRS
    have hTakenEq : packet.taken = ⟨req, rep, ended⟩ := by
      unfold Udp.Host.PendingSend.taken; rw [hReq, hSrc, hEnd]
    have hSendB : before.res.udp.sending =
        earlier.map Udp.Host.PendingSend.taken ++ ⟨req, rep, ended⟩ :: later.map Udp.Host.PendingSend.taken := by
      rw [← hAgB, hPendB, List.map_append, List.map_cons, hTakenEq]
    have hRunStep : Udp.Host.RunStep (Message := Msg) before.res.udp
        (refuseEv fNow req rep ended r) after.res.udp := by
      rw [hUdpA]
      simpa only [List.map_append] using refuseEv_step hSendB hProj
    have hFact : (refuseEv fNow req rep ended r).Factual
        (effectiveConfigFacts facts₀ c₀ before.live) before.res.udp :=
      refuseEv_factual hFNow
    have hPendStep : Udp.Host.pendingSendsStep before.res.udp.host
        (refuseEv fNow req rep ended r) before.res.pending after.res.pending := by
      rw [hPendB, hPendA]
      exact refuseEv_pending (packet := packet) hRS hEnd hNotFail
    exact ⟨hLive, hAgB, hAgA, hFact, hRunStep, hPendStep⟩

/-- Whole-trace projection from `retainedUdpForm` back to `udpConfiguredForm`
preserving `Rfc.Runs`, `Kept`, and all four boundary lists identically whenever
every event in the trace satisfies `RetainedEventProjects`. -/
theorem retainedUdpForm_project_to_configured {facts₀ : Udp.Host.Facts} {c₀ : Cfg}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem} {q : RunWithConfig}
    (hRun : Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀) l q)
    (hKept : Kept (retainedUdpForm facts₀ c₀) udpPullReading l h)
    (hAll : ∀ ev ∈ l, RetainedEventProjects ev) :
    Rfc.Runs (udpConfiguredInit facts₀) (UdpConfiguredEvent.step facts₀ c₀)
      (l.map RetainedUdpEvent.toConfigured) q ∧
    Kept (udpConfiguredForm facts₀ c₀) udpPullReading
      (l.map RetainedUdpEvent.toConfigured) h := by
  have projRun : ∀ (ls : List RetainedUdpEvent) (st : RunWithConfig),
      Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀) ls st →
      (∀ ev ∈ ls, RetainedEventProjects ev) →
      Rfc.Runs (udpConfiguredInit facts₀) (UdpConfiguredEvent.step facts₀ c₀)
        (ls.map RetainedUdpEvent.toConfigured) st := by
    intro ls st hr hall
    induction hr with
    | nil hinit => exact .nil hinit
    | snoc _ hstep ih =>
      rw [List.map_append, List.map_singleton]
      exact .snoc (ih (fun e he => hall e (List.mem_append_left _ he)))
        (retainedUdpEvent_step_toConfigured hstep (hall _ (List.mem_append_right _ List.mem_cons_self)))
  have projected := projRun l q hRun hAll
  refine ⟨projected, ⟨_, projected⟩, ?_, ?_, ?_, ?_⟩
  · rw [flatMap_map_ret (retainedUdpForm facts₀ c₀).below _ RetainedUdpEvent.toConfigured
      (RetainedUdpEvent.toConfigured_below facts₀ c₀)]
    exact hKept.below
  · rw [flatMap_map_ret (retainedUdpForm facts₀ c₀).above _ RetainedUdpEvent.toConfigured
      (RetainedUdpEvent.toConfigured_above facts₀ c₀)]
    exact hKept.above
  · change List.Forall₂ udpPullReading.up (ups h) ((l.map RetainedUdpEvent.toConfigured).flatMap _)
    rw [flatMap_map_ret (retainedUdpForm facts₀ c₀).up _ RetainedUdpEvent.toConfigured
      (RetainedUdpEvent.toConfigured_up facts₀ c₀)]
    exact hKept.up
  · change List.Forall₂ udpPullReading.down (downs h) ((l.map RetainedUdpEvent.toConfigured).flatMap _)
    rw [flatMap_map_ret (retainedUdpForm facts₀ c₀).down _ RetainedUdpEvent.toConfigured
      (RetainedUdpEvent.toConfigured_down facts₀ c₀)]
    exact hKept.down

end LiftAndProjection

#print axioms retainedSendAllowed_never_sends_withdrawn_any
#print axioms retainedSendAllowed_forbids_doesNotFit_when_fits
#print axioms retainedUdpEvent_step_forbids_withdrawn_send
#print axioms udpConfiguredForm_lift_retained
#print axioms retainedUdpForm_refresh_step
#print axioms RetainedUdpEvent.toConfigured_below
#print axioms RetainedUdpEvent.toConfigured_above
#print axioms RetainedUdpEvent.toConfigured_up
#print axioms RetainedUdpEvent.toConfigured_down
#print axioms retainedSend_projects_of_compatible
#print axioms retainedRefuse_doesNotFit_projects
#print axioms retainedRefuse_explicit_projects
#print axioms retainedUdpEvent_step_toConfigured
#print axioms retainedUdpForm_project_to_configured

end StackGlue.Poll
