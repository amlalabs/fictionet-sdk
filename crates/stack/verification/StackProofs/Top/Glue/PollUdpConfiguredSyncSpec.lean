import StackProofs.Top.Glue.PollEntryUdpSizeReplay
import UdpLayer.Lemmas.Sim.HostAddress
import UdpLayer.Top.Form.Configured
import UdpLayer.Top.Form.PullProjection
import UdpLayer.Top.Form.RetainedProjects

/-! Over the evolving UDP configuration form (`UdpLayerTop.udpConfiguredForm`): minimal
native-vs-RFC counterexamples, the relation whose addresses are checked or still
to be checked (`UdpConfiguredRel`), and bidirectional `UdpReportPullRel` / `UdpSizeStateRel`
embeddings.

`FittingQueueSourcesCompatible` is what a sync asks of the queued sends.
Not covered: the link takes 1500 octets and the host has 10.0.0.1; a socket queues 1,400
octets; the link takes 1279 and the host has 10.0.0.9 instead; the link takes 1500 again. The
datagram stays queued, fits again, and its source is no longer one the settings give. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section EvolvingConfigAndCounterexamples

/-- Minimal counterexample to static `Udp.Host.Facts` across a source-address change. -/
theorem static_facts_blocks_source_change
    (hPre hPost : Udp.Host.HostView) (qry : Udp.Host.Query)
    (rPre rPost : Udp.Host.Result Msg) (qPre qPost : Udp.Host.Run)
    (hDiff : hPre.addresses ≠ hPost.addresses) (facts : Udp.Host.Facts)
    (h1 : Udp.Host.Ev.Factual (Message := Msg) facts qPre (.step (.query hPre qry) rPre))
    (h2 : Udp.Host.Ev.Factual (Message := Msg) facts qPost (.step (.query hPost qry) rPost)) :
    False := by
  change hPre = facts.host at h1; change hPost = facts.host at h2
  exact hDiff (by rw [h1, h2])

/-- Minimal counterexample to emitting `DoesNotFit` for a fitting queued send
whose local source was removed (`crates/layers/udp/src/lib.rs:2018, 2040-2043`
`Udp::unsendable` vs `rfc/udp` `RefusalAllowed`). -/
theorem unsendable_removed_source_doesNotFit_conflict
    (f : Udp.Host.SendFacts) (req : Udp.Host.SendRequest)
    (hFits : Udp.Host.SendFits f req)
    (hAllowed : Udp.Host.SendAllowed f req (.refused .doesNotFit)) : False :=
  hAllowed hFits

/-- Minimal counterexample to primary-source drift on a queued unspecified-source
send (`UdpLayer/Inv/Sim.lean:404` and `rfc/udp` `SendAllowed`). -/
theorem primary_source_change_blocks_unspecified_queued_send
    (f : Udp.Host.SendFacts) (req : Udp.Host.SendRequest) (a b : Udp.Host.Address)
    (o : Udp.Host.IpSend) (hNone : req.source = none)
    (hChosen : f.chosenSource = some b) (hNe : b ≠ a)
    (hAllowed : Udp.Host.SendAllowed f req (.sent o (some a))) : False := by
  obtain ⟨src, _, _, _, _, _, _, _, _, hSrc, hRep, _, _, _, _⟩ := hAllowed
  simp only [Udp.Host.sendSource, hNone, hChosen, Option.some.injEq] at hSrc
  exact hNe (hSrc.trans (hRep a rfl).symm)

end EvolvingConfigAndCounterexamples

section OrthogonalRelationAndEmbeddings

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

/-- Compatibility of every currently queued send in `q.sending` with target live `c'`. -/
def QueueSourcesCompatible (c' : Cfg) (q : Udp.Host.Run) : Prop :=
  ∀ p ∈ q.sending,
    ∃ a, p.source = some a ∧
      ((p.req.source = some a ∧ a.isV4 = true ∧ a.zero = true) ∨
       (a ∈ hostAddressesOf c' ∧ Udp.Host.sendSource (sendFactsOf c' [] [] p.req) p.req = some a))

theorem queueSourcesCompatible_nil (c' : Cfg) (q : Udp.Host.Run) (hNil : q.sending = []) :
    QueueSourcesCompatible c' q := by
  intro p hp; rw [hNil] at hp; cases hp

theorem queueSourcesCompatible_of_subset {c' : Cfg} {q q' : Udp.Host.Run}
    (hSub : ∀ p, p ∈ q'.sending → p ∈ q.sending) (hCompat : QueueSourcesCompatible c' q) :
    QueueSourcesCompatible c' q' :=
  fun p hp => hCompat p (hSub p hp)

theorem queueSourcesCompatible_of_same_sources {c c' : Cfg} {q : Udp.Host.Run}
    (hs4 : c'.s4 = c.s4) (hs6 : c'.s6 = c.s6) (haddrs : c'.addrs = c.addrs)
    (hCompat : QueueSourcesCompatible c q) : QueueSourcesCompatible c' q := by
  have hHost := hostAddressesOf_congr hs4 hs6 haddrs
  have hSrc : ∀ req, Udp.Host.sendSource (sendFactsOf c' [] [] req) req =
      Udp.Host.sendSource (sendFactsOf c [] [] req) req := by
    intro req; simp only [Udp.Host.sendSource, sendFactsOf, hs4, hs6]
  intro p hp; obtain ⟨a, hrep, hcase⟩ := hCompat p hp
  exact ⟨a, hrep, hcase.imp id (fun ⟨hm, hs⟩ => ⟨hHost ▸ hm, (hSrc p.req).trans hs⟩)⟩

/-- `QueueSourcesCompatible`, asked only of the queued sends that fit under `c'`: one that does not fit
is refused for its size when its turn comes, whatever its source.

Not covered: the link takes 1500 octets and the host has 10.0.0.1; a socket queues 1,400
octets; the link takes 1279 and the host has 10.0.0.9 instead; the link takes 1500 again. The
datagram stays queued, fits again, and its source is no longer one the settings give. -/
def FittingQueueSourcesCompatible (c' : Cfg) (q : Udp.Host.Run) : Prop :=
  ∀ p ∈ q.sending, Udp.Host.SendFits (sendFactsOf c' [] [] p.req) p.req →
    ∃ a, p.source = some a ∧
      ((p.req.source = some a ∧ a.isV4 = true ∧ a.zero = true) ∨
       (a ∈ hostAddressesOf c' ∧ Udp.Host.sendSource (sendFactsOf c' [] [] p.req) p.req = some a))

theorem QueueSourcesCompatible.fitting {c' : Cfg} {q : Udp.Host.Run}
    (compatible : QueueSourcesCompatible c' q) : FittingQueueSourcesCompatible c' q :=
  fun p queued _ => compatible p queued

/-- It gives what the configured run asks of the sources. -/
theorem FittingQueueSourcesCompatible.suit {c' : Cfg} {q : Udp.Host.Run}
    (compatible : FittingQueueSourcesCompatible c' q) : FittingSourcesSuit c' q.sending := by
  intro p queued fits src reported
  obtain ⟨a, told, suits⟩ := compatible p queued fits
  obtain rfl := Option.some.inj (told.symm.trans reported)
  exact suits

/-- The same defaults and no address less: a source that suited the settings suits the new ones. -/
theorem SourceSuits.of_settings {c c' : Cfg} {req : Udp.Host.SendRequest} {src : Udp.Host.Address}
    (hs4 : c'.s4 = c.s4) (hs6 : c'.s6 = c.s6) (hosts : ∀ a, a ∈ hostAddressesOf c → a ∈ hostAddressesOf c')
    (suits : SourceSuits c req src) : SourceSuits c' req src :=
  suits.imp_right fun ⟨held, picked⟩ => ⟨hosts _ held, by
    rw [← picked]; simp only [Udp.Host.sendSource, sendFactsOf, hs4, hs6]⟩

/-- Staged raw source update written by `.setSources` before `Udp.check_sources`. -/
structure PendingSourceCheck (mem : memory.Memory UM U P Rows Addr)
    (c₀ : Cfg) (s : UdpState) (q : RunWithConfig) where
  raw4 : U32
  raw6 : U128
  rawAddrs : Addr
  old4 : U32
  old6 : U128
  oldAddrs : Addr
  targetAddrs : UdpEffect.AddressLists
  src4Eq : s.source4 = raw4
  src6Eq : s.source6 = raw6
  addrsEq : s.addresses = rawAddrs
  readsTarget : UdpEffect.ReadsAs mem.AddressListInst rawAddrs targetAddrs
  targetOk : CfgOk { cfgWithLive c₀ q.live with
    s4 := UdpEffect.source4Of raw4 targetAddrs, s6 := raw6, addrs := targetAddrs }

/-- UDP at its live configuration: with its queue checked against it, or with new addresses told and the
queue still at the old ones. -/
inductive UdpConfiguredMode (mem : memory.Memory UM U P Rows Addr)
    (c₀ : Cfg) (s : UdpState) (q : RunWithConfig)
    (ups : List Up') (n : Usize) (tagged : List (Usize × Udp.Host.PendingSend)) : Prop where
  | synced (body : UdpSizeNormalBody mem (cfgWithLive c₀ q.live) s q.res ups n tagged)
  | pendingCheck (p : PendingSourceCheck mem c₀ s q)
      (body : UdpSizeNormalBody mem (cfgWithLive c₀ q.live)
        { s with source4 := p.old4, source6 := p.old6, addresses := p.oldAddrs } q.res ups n tagged)

/-- Full evolving-configuration UDP state relation. -/
structure UdpConfiguredRel (mem : memory.Memory UM U P Rows Addr)
    (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize) (s : UdpState)
    (l : List UdpConfiguredEvent) (h : List UdpPullHistoryItem)
    (q : RunWithConfig) (tagged : List (Usize × Udp.Host.PendingSend)) : Prop where
  run : Rfc.Runs (udpConfiguredInit facts₀) (UdpConfiguredEvent.step facts₀ c₀) l q
  kept : Kept (udpConfiguredForm facts₀ c₀) udpPullReading l h
  mode : UdpConfiguredMode mem c₀ s q (ups (projectUdpHistory h)) n tagged

/-- Existential evolving-configuration UDP invariant matching `UdpSyncStep`. -/
def UdpConfiguredInv (mem : memory.Memory UM U P Rows Addr) (c₀ : Cfg) (facts₀ : Udp.Host.Facts)
    (n : Usize) (s : UdpState) (h : List UdpPullHistoryItem) : Prop :=
  ∃ l q tagged, UdpConfiguredRel mem c₀ facts₀ n s l h q tagged

theorem UdpConfiguredRel.count_eq {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg}
    {facts₀ : Udp.Host.Facts} {n : Usize} {s : UdpState} {l : List UdpConfiguredEvent}
    {h : List UdpPullHistoryItem} {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (rel : UdpConfiguredRel mem c₀ facts₀ n s l h q tagged) :
    mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows = ok n := by
  cases rel.mode with
  | synced body => exact body.sim.count
  | pendingCheck _ body => exact body.sim.count

/-- Lossless upgrade from `UdpReportPullRel` to a checked `UdpConfiguredRel`. -/
theorem UdpConfiguredRel.of_udpReportPullRel
    {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : UdpState} {l : List UdpPullEvent} {h : List UdpPullHistoryItem}
    (rel : UdpReportPullRel mem c₀ facts₀ n s l h) :
    ∃ q tagged, UdpConfiguredRel mem c₀ facts₀ n s (l.map UdpConfiguredEvent.pull) h
      { res := q, live := none } tagged ∧ q.ReportSlotSound := by
  obtain ⟨kept, q, tagged, rcr, slotSound⟩ := rel
  obtain ⟨liftedRun, liftedKept⟩ := udpConfiguredForm_lift_pull (c₀ := c₀) rcr.run kept
  exact ⟨q, tagged, ⟨liftedRun, liftedKept, .synced
    ⟨rcr.sim, rcr.agrees, rcr.queueMap, rcr.heads, rcr.fifo,
     rcr.tailsReady, rcr.tagPresent, rcr.emptyReady⟩⟩, slotSound⟩

/-- Lossless recovery of exact `UdpReportPullRel` on unchanged configuration. -/
theorem UdpConfiguredRel.to_udpReportPullRel_of_initial
    {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : UdpState} {l₀ : List UdpPullEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (rel : UdpConfiguredRel mem c₀ facts₀ n s (l₀.map UdpConfiguredEvent.pull) h q tagged)
    (body : UdpSizeNormalBody mem c₀ s q.res (ups (projectUdpHistory h)) n tagged)
    (hSlot : q.res.ReportSlotSound) : UdpReportPullRel mem c₀ facts₀ n s l₀ h := by
  have lowerRun : ∀ (l : List UdpPullEvent) (st : RunWithConfig),
      Rfc.Runs (udpConfiguredInit facts₀) (UdpConfiguredEvent.step facts₀ c₀) (l.map UdpConfiguredEvent.pull) st →
      st.live = none ∧ Rfc.Runs (fun r : Udp.Host.RunWithResolution =>
        facts₀.Coherent ∧ r = { udp := { host := { ports := [] } } })
        (Udp.Host.ResolutionEvent.step (Message := Msg) facts₀) (udpPullLog l) st.res := by
    intro l; induction l using List.reverseRecOn with
    | nil =>
      intro st hr; generalize hxs : ([] : List UdpPullEvent).map UdpConfiguredEvent.pull = xs at hr
      cases hr with | nil hinit => exact ⟨by rw [hinit.2], .nil ⟨hinit.1, by rw [hinit.2]⟩⟩ | snoc _ _ => simp at hxs
    | append_singleton l e ih =>
      intro st hr; rw [List.map_append, List.map_singleton] at hr
      generalize hxs : l.map UdpConfiguredEvent.pull ++ [UdpConfiguredEvent.pull e] = xs at hr
      cases hr with
      | nil _ => simp at hxs
      | snoc hprev hstep =>
        have hlEq := List.append_inj_left' hxs rfl; have hevEq := List.singleton_inj.mp (List.append_inj_right' hxs rfl)
        subst hlEq; subst hevEq; obtain ⟨hPrevLive, hPrevRun⟩ := ih _ hprev; rw [udpPullLog_append]
        cases e with
        | reportPull _ => dsimp only [UdpConfiguredEvent.step] at hstep; subst hstep; simpa [udpPullLog] using ⟨hPrevLive, hPrevRun⟩
        | base _ => obtain ⟨hLiveEq, hStepBase⟩ := hstep; rw [hPrevLive] at hStepBase; exact ⟨hLiveEq.trans hPrevLive, by simpa [udpPullLog] using Rfc.Runs.snoc hPrevRun hStepBase⟩
  obtain ⟨_, hBaseRun⟩ := lowerRun l₀ q rel.run
  have hKeptPull : Kept (udpPullForm facts₀) udpPullReading l₀ h := by
    refine ⟨⟨q.res, hBaseRun⟩, ?_, ?_, ?_, ?_⟩
    · have hb := rel.kept.below; rwa [flatMap_map_of_eq (udpPullForm facts₀).below _ UdpConfiguredEvent.pull (fun _ => rfl)] at hb
    · have ha := rel.kept.above; rwa [flatMap_map_of_eq (udpPullForm facts₀).above _ UdpConfiguredEvent.pull (fun _ => rfl)] at ha
    · have hu := rel.kept.up; change List.Forall₂ udpPullReading.up (ups h) ((l₀.map UdpConfiguredEvent.pull).flatMap _) at hu
      rwa [flatMap_map_of_eq (udpPullForm facts₀).up _ UdpConfiguredEvent.pull (fun _ => rfl)] at hu
    · have hd := rel.kept.down; change List.Forall₂ udpPullReading.down (downs h) ((l₀.map UdpConfiguredEvent.pull).flatMap _) at hd
      rwa [flatMap_map_of_eq (udpPullForm facts₀).down _ UdpConfiguredEvent.pull (fun _ => rfl)] at hd
  exact ⟨hKeptPull, q.res, tagged, ⟨hBaseRun, kept_project_udp_pull hKeptPull, body.sim, body.agrees,
    body.queueMap, body.heads, body.fifo, body.tailsReady, body.tagPresent, body.emptyReady⟩, hSlot⟩

/-- Lossless upgrade from dynamic-sizes `UdpSizeStateRel` to `.synced` `UdpConfiguredRel`. -/
def UdpSizeEvent.toConfigured (c₀ : Cfg) : UdpSizeEvent → UdpConfiguredEvent
  | .pull e => .pull e | .setSizes z4 z6 => .configure ((UdpLiveCfg.ofCfg c₀).withSizes z4 z6)

def RunWithSizes.toConfig (c₀ : Cfg) (q : RunWithSizes) : RunWithConfig :=
  { res := q.res, live := q.appliedSizes.map (fun p => (UdpLiveCfg.ofCfg c₀).withSizes p.1 p.2) }

theorem UdpConfiguredRel.of_udpSizeStateRel
    {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : UdpState} {l : List UdpSizeEvent} {h : List UdpPullHistoryItem} {q : RunWithSizes}
    {tagged : List (Usize × Udp.Host.PendingSend)} (hb : FactsMatchesBase facts₀ c₀)
    (rel : UdpSizeStateRel mem c₀ facts₀ n s l h q tagged) :
    UdpConfiguredRel mem c₀ facts₀ n s (l.map (UdpSizeEvent.toConfigured c₀)) h (q.toConfig c₀) tagged := by
  have hCfgEq : ∀ sz, cfgWithLive c₀ (sz.map (fun p => (UdpLiveCfg.ofCfg c₀).withSizes p.1 p.2)) =
      cfgWithSizes c₀ sz := fun sz => by cases sz <;> rfl
  have hFactsEq : ∀ sz,
      effectiveConfigFacts facts₀ c₀ (sz.map (fun p => (UdpLiveCfg.ofCfg c₀).withSizes p.1 p.2)) =
      effectiveFacts facts₀ sz := by
    intro sz; cases sz with
    | none => rfl
    | some p =>
      change factsWithLive facts₀ { c₀ with z4 := p.1, z6 := p.2 } = factsWithSizes facts₀ p.1 p.2
      have hSend : sendFactsOf { c₀ with z4 := p.1, z6 := p.2 } = (factsWithSizes facts₀ p.1 p.2).sendFacts :=
        (factsWithSizes_sendFacts p.1 p.2 hb.sendFacts).symm
      have hView : hostViewOf { c₀ with z4 := p.1, z6 := p.2 } = (factsWithSizes facts₀ p.1 p.2).host := by
        dsimp only [factsWithSizes]; rw [hb.host]; simp only [hostViewOf, hostAddressesOf]
        congr 1; congr 1; funext _ dst _; by_cases hv : dst.isV4 <;> simp [hv]
      have hAddr : hostAddressesOf { c₀ with z4 := p.1, z6 := p.2 } = facts₀.hostAddresses := by rw [hb.hostAddresses]; rfl
      cases facts₀; dsimp only [factsWithLive, factsWithSizes] at hSend hView hAddr ⊢; rw [hAddr, hView, hSend]
  have hRun : ∀ (ls : List UdpSizeEvent) (qs : RunWithSizes),
      Rfc.Runs (udpSizeInit facts₀) (UdpSizeEvent.step facts₀) ls qs →
      Rfc.Runs (udpConfiguredInit facts₀) (UdpConfiguredEvent.step facts₀ c₀)
        (ls.map (UdpSizeEvent.toConfigured c₀)) (qs.toConfig c₀) := by
    intro ls; induction ls using List.reverseRecOn with
    | nil =>
      intro qs hr; generalize hxs : ([] : List UdpSizeEvent) = xs at hr
      cases hr with | nil hinit => exact .nil ⟨hinit.1, by rw [hinit.2]; rfl⟩ | snoc _ _ => simp at hxs
    | append_singleton ls e ih =>
      intro qs hr; generalize hxs : ls ++ [e] = xs at hr
      cases hr with
      | nil _ => simp at hxs
      | snoc hprev hstep =>
        have hlEq := List.append_inj_left' hxs rfl; have hevEq := List.singleton_inj.mp (List.append_inj_right' hxs rfl)
        subst hlEq; subst hevEq; rw [List.map_append, List.map_singleton]; refine .snoc (ih _ hprev) ?_
        cases e with
        | pull pe => cases pe with
          | base _ => obtain ⟨hSz, hStep⟩ := hstep; refine ⟨congrArg (Option.map _) hSz, ?_⟩; dsimp only [RunWithSizes.toConfig]; rw [hFactsEq]; exact hStep
          | reportPull _ => dsimp only [UdpSizeEvent.step] at hstep; subst hstep; rfl
        | setSizes _ _ => dsimp only [UdpSizeEvent.step] at hstep; subst hstep; rfl
  have hMapFlat : ∀ {α : Type} (f : UdpSizeEvent → List α) (g : UdpConfiguredEvent → List α)
      (_ : ∀ e, g (e.toConfigured c₀) = f e) (ls : List UdpSizeEvent),
      (ls.map (UdpSizeEvent.toConfigured c₀)).flatMap g = ls.flatMap f := fun f g hfg ls => by
    induction ls with | nil => rfl | cons _ _ ih => simp only [List.map_cons, List.flatMap_cons, hfg, ih]
  have run' := hRun l q rel.run
  refine ⟨run', ⟨⟨_, run'⟩, ?_, ?_, ?_, ?_⟩, .synced (by
    change UdpSizeNormalBody mem (cfgWithLive c₀ (q.toConfig c₀).live) s q.res _ n tagged
    rw [show (q.toConfig c₀).live = q.appliedSizes.map (fun p => (UdpLiveCfg.ofCfg c₀).withSizes p.1 p.2) from rfl, hCfgEq]
    exact rel.body)⟩
  · rw [hMapFlat (udpSizeForm facts₀).below _ (fun | .pull _ => rfl | .setSizes _ _ => rfl)]; exact rel.kept.below
  · rw [hMapFlat (udpSizeForm facts₀).above _ (fun | .pull _ => rfl | .setSizes _ _ => rfl)]; exact rel.kept.above
  · change List.Forall₂ udpPullReading.up (ups h) ((l.map (UdpSizeEvent.toConfigured c₀)).flatMap _)
    rw [hMapFlat (udpSizeForm facts₀).up _ (fun | .pull _ => rfl | .setSizes _ _ => rfl)]; exact rel.kept.up
  · change List.Forall₂ udpPullReading.down (downs h) ((l.map (UdpSizeEvent.toConfigured c₀)).flatMap _)
    rw [hMapFlat (udpSizeForm facts₀).down _ (fun | .pull _ => rfl | .setSizes _ _ => rfl)]; exact rel.kept.down

/-- Updating UDP sources with values already matching live config keeps `.synced` with 0 events. -/
theorem UdpConfiguredRel.set_sources_same
    {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : UdpState} {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {v4 : U32} {v6 : U128} {addrs : Addr}
    (rel : UdpConfiguredRel mem c₀ facts₀ n s l h q tagged)
    (hSynced : UdpSizeNormalBody mem (cfgWithLive c₀ q.live) s q.res (ups (projectUdpHistory h)) n tagged)
    (hv4 : v4 = (cfgWithLive c₀ q.live).s4) (hv6 : v6 = (cfgWithLive c₀ q.live).s6)
    (haddrs : UdpEffect.ReadsAs mem.AddressListInst addrs (cfgWithLive c₀ q.live).addrs) :
    UdpConfiguredRel mem c₀ facts₀ n { s with source4 := v4, source6 := v6, addresses := addrs } l h q tagged := by
  exact ⟨rel.run, rel.kept, .synced { hSynced with sim := { hSynced.sim with config :=
    { hSynced.sim.config with source4 := hv4, source6 := hv6, addresses := haddrs } } }⟩

/-- Staging a valid live source update from `.synced` into `.pendingCheck`, preserving `UdpSizeNormalBody`. -/
theorem UdpConfiguredRel.set_sources_pending
    {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : UdpState} {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {v4 : U32} {v6 : U128} {addrs : Addr}
    {targetAddrs : UdpEffect.AddressLists}
    (rel : UdpConfiguredRel mem c₀ facts₀ n s l h q tagged)
    (hSynced : UdpSizeNormalBody mem (cfgWithLive c₀ q.live) s q.res (ups (projectUdpHistory h)) n tagged)
    (hReads : UdpEffect.ReadsAs mem.AddressListInst addrs targetAddrs)
    (hOk : CfgOk { cfgWithLive c₀ q.live with s4 := UdpEffect.source4Of v4 targetAddrs, s6 := v6, addrs := targetAddrs }) :
    UdpConfiguredRel mem c₀ facts₀ n { s with source4 := v4, source6 := v6, addresses := addrs } l h q tagged := by
  let s' : UdpState := { s with source4 := v4, source6 := v6, addresses := addrs }
  have hRestore : { s' with source4 := s.source4, source6 := s.source6, addresses := s.addresses } = s := by cases s; rfl
  refine ⟨rel.run, rel.kept, .pendingCheck
    ⟨v4, v6, addrs, s.source4, s.source6, s.addresses, targetAddrs, rfl, rfl, rfl, hReads, hOk⟩
    (by rw [hRestore]; exact hSynced)⟩

end OrthogonalRelationAndEmbeddings

#print axioms static_facts_blocks_source_change
#print axioms unsendable_removed_source_doesNotFit_conflict
#print axioms primary_source_change_blocks_unspecified_queued_send
#print axioms queueSourcesCompatible_nil
#print axioms queueSourcesCompatible_of_subset
#print axioms queueSourcesCompatible_of_same_sources
#print axioms UdpConfiguredRel.count_eq
#print axioms UdpConfiguredRel.of_udpReportPullRel
#print axioms UdpConfiguredRel.to_udpReportPullRel_of_initial
#print axioms UdpConfiguredRel.of_udpSizeStateRel
#print axioms UdpConfiguredRel.set_sources_same
#print axioms UdpConfiguredRel.set_sources_pending

end StackGlue.Poll
