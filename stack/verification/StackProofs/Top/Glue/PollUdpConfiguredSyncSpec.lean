import StackProofs.Top.Glue.PollEntryUdpSizeReplay

/-! Evolving UDP configuration RFC form (`udpConfiguredForm`), minimal
native-vs-RFC counterexamples, orthogonal `sourceMode × sizeMode` relation
(`UdpConfiguredRel`), and bidirectional `UdpReportPullRel` / `UdpSizeStateRel`
embeddings. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section EvolvingConfigAndCounterexamples

/-- Mutable live UDP configuration fields updated by `sync_sockets_slow`. -/
structure UdpLiveCfg where
  s4 : U32
  s6 : U128
  addrs : UdpEffect.AddressLists
  z4 : Usize
  z6 : Usize

def UdpLiveCfg.ofCfg (c : Cfg) : UdpLiveCfg :=
  { s4 := c.s4, s6 := c.s6, addrs := c.addrs, z4 := c.z4, z6 := c.z6 }

def UdpLiveCfg.withSizes (live : UdpLiveCfg) (z4 z6 : Usize) : UdpLiveCfg :=
  { live with z4 := z4, z6 := z6 }

def cfgWithLive (c₀ : Cfg) : Option UdpLiveCfg → Cfg
  | none => c₀
  | some live =>
      { c₀ with s4 := live.s4, s6 := live.s6, addrs := live.addrs, z4 := live.z4, z6 := live.z6 }

/-- Update `hostAddresses`, `host`, and `sendFacts` in `Udp.Host.Facts` to live `c`. -/
def factsWithLive (facts₀ : Udp.Host.Facts) (c : Cfg) : Udp.Host.Facts :=
  { facts₀ with hostAddresses := hostAddressesOf c, host := hostViewOf c, sendFacts := sendFactsOf c }

def effectiveConfigFacts (facts₀ : Udp.Host.Facts) (c₀ : Cfg) : Option UdpLiveCfg → Udp.Host.Facts
  | none => facts₀
  | some live => factsWithLive facts₀ (cfgWithLive c₀ (some live))

/-- Immutable base-fact equations satisfied by `Udp.Host.udpLayerFacts` for `c₀`. -/
structure FactsMatchesBase (facts₀ : Udp.Host.Facts) (c₀ : Cfg) : Prop where
  settings : facts₀.settings = { receiveBuffer := some c₀.cap }
  sendBuffer : facts₀.sendBuffer = some c₀.cap
  maxSendOptions : facts₀.maxSendOptions = some 0
  sendTunnelPorts : facts₀.sendTunnelPorts = Udp.noTunnelPorts
  localFragmentation : facts₀.localFragmentation = false
  hostAddresses : facts₀.hostAddresses = hostAddressesOf c₀
  host : facts₀.host = hostViewOf c₀
  sendFacts : facts₀.sendFacts = sendFactsOf c₀

theorem factsWithLive_eq_self {facts₀ : Udp.Host.Facts} {c₀ : Cfg}
    (hb : FactsMatchesBase facts₀ c₀) : factsWithLive facts₀ c₀ = facts₀ := by
  obtain ⟨_, _, _, _, _, ha, hh, hs⟩ := hb
  cases facts₀; dsimp only [factsWithLive] at ha hh hs ⊢; rw [ha, hh, hs]

theorem factsWithLive_coherent {facts₀ : Udp.Host.Facts} {c₀ c : Cfg}
    (hcoh : facts₀.Coherent) (hb : FactsMatchesBase facts₀ c₀)
    (hcap : c.cap = c₀.cap) (hcfg : CfgOk c) : (factsWithLive facts₀ c).Coherent :=
  factsCoherent_of_cfg hcfg (factsWithLive facts₀ c)
    (by simp [factsWithLive, hb.settings, hcap]) (by simp [factsWithLive, hb.sendBuffer, hcap])
    (by simp [factsWithLive, hb.maxSendOptions]) rfl
    (by simp [factsWithLive, hb.sendTunnelPorts]) (by simp [factsWithLive, hb.localFragmentation])
    rfl rfl hcoh.2.2.2.2.2.1 hcoh.2.2.2.2.2.2.1

theorem effectiveConfigFacts_coherent {facts₀ : Udp.Host.Facts} {c₀ : Cfg}
    (live : Option UdpLiveCfg) (hcoh : facts₀.Coherent) (hb : FactsMatchesBase facts₀ c₀)
    (hcfg : CfgOk (cfgWithLive c₀ live)) : (effectiveConfigFacts facts₀ c₀ live).Coherent := by
  cases live with | none => exact hcoh | some lv => exact factsWithLive_coherent hcoh hb rfl hcfg

theorem effectiveConfigFacts_sendFacts {facts₀ : Udp.Host.Facts} {c₀ : Cfg}
    (live : Option UdpLiveCfg) (h : facts₀.sendFacts = sendFactsOf c₀) :
    (effectiveConfigFacts facts₀ c₀ live).sendFacts = sendFactsOf (cfgWithLive c₀ live) := by
  cases live with | none => exact h | some _ => rfl

/-- Host state for evolving UDP configuration alongside `RunWithResolution`. -/
structure RunWithConfig where
  res : Udp.Host.RunWithResolution
  live : Option UdpLiveCfg := none

/-- Evolving-configuration UDP RFC events: ordinary `UdpPullEvent`s plus internal `.configure`. -/
inductive UdpConfiguredEvent where
  | pull (event : UdpPullEvent)
  | configure (live : UdpLiveCfg)

def udpConfiguredInit (facts₀ : Udp.Host.Facts) (q : RunWithConfig) : Prop :=
  facts₀.Coherent ∧ q = { res := { udp := { host := { ports := [] } } }, live := none }

def UdpConfiguredEvent.step (facts₀ : Udp.Host.Facts) (c₀ : Cfg) (before : RunWithConfig)
    (ev : UdpConfiguredEvent) (after : RunWithConfig) : Prop :=
  match ev with
  | .pull (.base e) =>
      after.live = before.live ∧
      Udp.Host.ResolutionEvent.step (Message := Msg)
        (effectiveConfigFacts facts₀ c₀ before.live) before.res e after.res
  | .pull (.reportPull _) => after = before
  | .configure lv => after = { before with live := some lv }

/-- Evolving-configuration UDP `Rfc` with unchanged boundary types and `udpPullReading`. -/
def udpConfiguredForm (facts₀ : Udp.Host.Facts) (c₀ : Cfg) :
    Rfc UdpConfiguredEvent (Sum (Udp.Host.FromIp Msg) Udp.Host.ResolutionInput)
      (Sum (Udp.Host.Up Msg) Bool) (Sum Udp.Host.Call Unit) Udp.Host.ToIp :=
  Rfc.ofSteps (udpConfiguredInit facts₀) (UdpConfiguredEvent.step facts₀ c₀)
    (fun q => q.res.pending = [] ∧ q.res.udp.errors = [])
    (fun | .pull e => (udpPullForm facts₀).below e | .configure _ => [])
    (fun | .pull e => (udpPullForm facts₀).above e | .configure _ => [])
    (fun | .pull e => (udpPullForm facts₀).up e | .configure _ => [])
    (fun | .pull e => (udpPullForm facts₀).down e | .configure _ => [])
    (fun _ => none)

private theorem flatMap_map_cfgPull {α : Type} (f : UdpPullEvent → List α)
    (g : UdpConfiguredEvent → List α) (h : ∀ e, g (.pull e) = f e) (l : List UdpPullEvent) :
    (l.map UdpConfiguredEvent.pull).flatMap g = l.flatMap f := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.flatMap_cons, h, ih]

/-- Lossless pre-sync log lift from `udpPullForm facts₀` into `udpConfiguredForm facts₀ c₀`. -/
theorem udpConfiguredForm_lift_pull {facts₀ : Udp.Host.Facts} {c₀ : Cfg}
    {log : List UdpPullEvent} {history : List UdpPullHistoryItem}
    {qRes : Udp.Host.RunWithResolution}
    (hRun : Rfc.Runs (fun st : Udp.Host.RunWithResolution =>
        facts₀.Coherent ∧ st = { udp := { host := { ports := [] } } })
      (Udp.Host.ResolutionEvent.step (Message := Msg) facts₀) (udpPullLog log) qRes)
    (hKept : Kept (udpPullForm facts₀) udpPullReading log history) :
    Rfc.Runs (udpConfiguredInit facts₀) (UdpConfiguredEvent.step facts₀ c₀)
      (log.map UdpConfiguredEvent.pull) { res := qRes, live := none } ∧
    Kept (udpConfiguredForm facts₀ c₀) udpPullReading (log.map UdpConfiguredEvent.pull) history := by
  have liftRun : ∀ (l : List UdpPullEvent) (q : Udp.Host.RunWithResolution),
      Rfc.Runs (fun st : Udp.Host.RunWithResolution =>
          facts₀.Coherent ∧ st = { udp := { host := { ports := [] } } })
        (Udp.Host.ResolutionEvent.step (Message := Msg) facts₀) (udpPullLog l) q →
      Rfc.Runs (udpConfiguredInit facts₀) (UdpConfiguredEvent.step facts₀ c₀)
        (l.map UdpConfiguredEvent.pull) { res := q, live := none } := by
    intro l; induction l using List.reverseRecOn with
    | nil =>
      intro q hr; generalize hxs : udpPullLog [] = xs at hr
      cases hr with
      | nil hinit => exact .nil ⟨hinit.1, by rw [hinit.2]⟩
      | snoc _ _ => simp [udpPullLog] at hxs
    | append_singleton l e ih =>
      intro q hr; rw [udpPullLog_append] at hr
      cases e with
      | reportPull empty =>
        rw [show udpPullLog [.reportPull empty] = [] from rfl, List.append_nil] at hr
        rw [List.map_append, List.map_singleton]; exact .snoc (ih q hr) rfl
      | base ev =>
        rw [show udpPullLog [.base ev] = [ev] from rfl] at hr
        generalize hxs : udpPullLog l ++ [ev] = xs at hr
        cases hr with
        | nil _ => simp at hxs
        | snoc hprev hstep =>
          have hlEq := List.append_inj_left' hxs rfl
          have hevEq := List.singleton_inj.mp (List.append_inj_right' hxs rfl)
          subst hlEq; subst hevEq
          rw [List.map_append, List.map_singleton]; exact .snoc (ih _ hprev) ⟨rfl, hstep⟩
  have lifted := liftRun log qRes hRun
  refine ⟨lifted, ⟨_, lifted⟩, ?_, ?_, ?_, ?_⟩
  · rw [flatMap_map_cfgPull (udpPullForm facts₀).below _ (fun _ => rfl)]; exact hKept.below
  · rw [flatMap_map_cfgPull (udpPullForm facts₀).above _ (fun _ => rfl)]; exact hKept.above
  · change List.Forall₂ udpPullReading.up (ups history) ((log.map UdpConfiguredEvent.pull).flatMap _)
    rw [flatMap_map_cfgPull (udpPullForm facts₀).up _ (fun _ => rfl)]; exact hKept.up
  · change List.Forall₂ udpPullReading.down (downs history) ((log.map UdpConfiguredEvent.pull).flatMap _)
    rw [flatMap_map_cfgPull (udpPullForm facts₀).down _ (fun _ => rfl)]; exact hKept.down

/-- Appending `.configure lv` updates `q.live` on unchanged boundary history `h`. -/
theorem udpConfiguredForm_configure_step {facts₀ : Udp.Host.Facts} {c₀ : Cfg}
    {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem} {q : RunWithConfig} (lv : UdpLiveCfg)
    (hRun : Rfc.Runs (udpConfiguredInit facts₀) (UdpConfiguredEvent.step facts₀ c₀) l q)
    (hKept : Kept (udpConfiguredForm facts₀ c₀) udpPullReading l h) :
    Rfc.Runs (udpConfiguredInit facts₀) (UdpConfiguredEvent.step facts₀ c₀) (l ++ [.configure lv]) { q with live := some lv } ∧
    Kept (udpConfiguredForm facts₀ c₀) udpPullReading (l ++ [.configure lv]) h := by
  have run' := Rfc.Runs.snoc hRun (show UdpConfiguredEvent.step facts₀ c₀ q (.configure lv) _ from rfl)
  refine ⟨run', ⟨_, run'⟩, ?_, ?_, ?_, ?_⟩
  · rw [List.flatMap_append, List.flatMap_singleton, show (udpConfiguredForm facts₀ c₀).below (.configure lv) = [] from rfl, List.append_nil]; exact hKept.below
  · rw [List.flatMap_append, List.flatMap_singleton, show (udpConfiguredForm facts₀ c₀).above (.configure lv) = [] from rfl, List.append_nil]; exact hKept.above
  · change List.Forall₂ udpPullReading.up (ups h) ((l ++ [UdpConfiguredEvent.configure lv]).flatMap _)
    rw [List.flatMap_append, List.flatMap_singleton, show (udpConfiguredForm facts₀ c₀).up (.configure lv) = [] from rfl, List.append_nil]; exact hKept.up
  · change List.Forall₂ udpPullReading.down (downs h) ((l ++ [UdpConfiguredEvent.configure lv]).flatMap _)
    rw [List.flatMap_append, List.flatMap_singleton, show (udpConfiguredForm facts₀ c₀).down (.configure lv) = [] from rfl, List.append_nil]; exact hKept.down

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
whose local source was removed (`layers/udp/src/lib.rs:2018, 2040-2043`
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

/-- Minimal counterexample to a consecutive `Udp.set_sizes` while
`send_error_at = UNFIT` (`layers/udp/src/lib.rs:1940-1945`). -/
theorem consecutive_set_sizes_unfit_conflict
    {UM U P Rows Addr : Type} {mem : memory.Memory UM U P Rows Addr}
    {u u' : Udp UM U P Rows Addr} {why : Nr} {z4 z6 : Usize}
    (hErr : u.send_error = some why) (hUnfit : u.send_error_at = UNFIT)
    (hRun : Udp.set_sizes mem u z4 z6 = ok u')
    (fNew : Udp.Host.SendFacts) (req : Udp.Host.SendRequest)
    (hFitsNew : Udp.Host.SendFits fNew req) :
    u'.send_error = some why ∧ u'.send_error_at = UNFIT ∧
    ¬ Udp.Host.SendAllowed fNew req (.refused .doesNotFit) := by
  unfold Udp.set_sizes at hRun
  simp only [hErr, core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at hRun
  have hEq := (Library.ok_inj hRun).symm
  subst u'
  exact ⟨rfl, hUnfit, fun hAll => hAll hFitsNew⟩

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
  have hHost : hostAddressesOf c' = hostAddressesOf c := by simp only [hostAddressesOf, hs4, hs6, haddrs]
  have hSrc : ∀ req, Udp.Host.sendSource (sendFactsOf c' [] [] req) req =
      Udp.Host.sendSource (sendFactsOf c [] [] req) req := by
    intro req; simp only [Udp.Host.sendSource, sendFactsOf, hs4, hs6]
  intro p hp; obtain ⟨a, hrep, hcase⟩ := hCompat p hp
  exact ⟨a, hrep, hcase.imp id (fun ⟨hm, hs⟩ => ⟨hHost ▸ hm, (hSrc p.req).trans hs⟩)⟩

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
  queueCompat : QueueSourcesCompatible
    { cfgWithLive c₀ q.live with
      s4 := UdpEffect.source4Of raw4 targetAddrs, s6 := raw6, addrs := targetAddrs } q.res.udp

/-- Orthogonal source-sync mode (`.synced` / `.pendingCheck`) paired with `UdpSizeMode`. -/
inductive UdpConfiguredMode (mem : memory.Memory UM U P Rows Addr)
    (c₀ : Cfg) (s : UdpState) (q : RunWithConfig)
    (ups : List Up') (n : Usize) (tagged : List (Usize × Udp.Host.PendingSend)) : Prop where
  | synced (sizeMode : UdpSizeMode mem (cfgWithLive c₀ q.live) s q.res ups n tagged)
  | pendingCheck (p : PendingSourceCheck mem c₀ s q)
      (sizeMode : UdpSizeMode mem (cfgWithLive c₀ q.live)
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
  | synced sm => cases sm with | normal _ b => exact b.sim.count | unfit _ _ _ _ _ _ b => exact b.sim.count
  | pendingCheck _ sm => cases sm with | normal _ b => exact b.sim.count | unfit _ _ _ _ _ _ b => exact b.sim.count

/-- Lossless upgrade from `UdpReportPullRel` to `.synced` + `.normal` `UdpConfiguredRel`. -/
theorem UdpConfiguredRel.of_udpReportPullRel
    {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : UdpState} {l : List UdpPullEvent} {h : List UdpPullHistoryItem}
    (rel : UdpReportPullRel mem c₀ facts₀ n s l h) :
    ∃ q tagged, UdpConfiguredRel mem c₀ facts₀ n s (l.map UdpConfiguredEvent.pull) h
      { res := q, live := none } tagged ∧ q.ReportSlotSound := by
  obtain ⟨kept, q, tagged, rcr, slotSound⟩ := rel
  obtain ⟨liftedRun, liftedKept⟩ := udpConfiguredForm_lift_pull (c₀ := c₀) rcr.run kept
  exact ⟨q, tagged, ⟨liftedRun, liftedKept, .synced (.normal rcr.sim.config.send_error
    ⟨rcr.sim, rcr.agrees, rcr.queueMap, rcr.heads, rcr.fifo,
     rcr.tailsReady, rcr.tagPresent, rcr.emptyReady⟩)⟩, slotSound⟩

private def projSumInl {α β : Type} : Sum α β → Option α
  | .inl a => some a
  | .inr _ => none

private def projTold : Told Ab UdpPullAnswer Nr → Option (Told Ab An Nr)
  | .record v => some (.record v)
  | .answer (.inl v) => some (.answer v)
  | .answer (.inr (.Up v)) => some (.record v)
  | .answer (.inr .Taken) | .answer (.inr .Nothing) => none
  | .never r => some (.never r)

private def projItem : UdpPullHistoryItem → Option UdpBaseHistoryItem
  | .below v => some (.below v) | .offered v => some (.offered v) | .unsent r => some (.unsent r)
  | .up v => (projTold v).map Calls.Ev.up | .above (.unit rq b) => some (.above (.unit rq b))
  | .above (.request rq) => some (.above (.request rq)) | .above (.call (.inl v)) => some (.above (.call v))
  | .above (.call (.inr ())) => none | .above (.refusal r) => some (.above (.refusal r))
  | .down v => some (.down v) | .deferred t => some (.deferred t)
  | .lost v => (projTold v).map Calls.Ev.lost | .released => some .released
  | .failedUp t => some (.failedUp t) | .failed t => some (.failed t)
  | .resolving t => some (.resolving t) | .waiting t => some (.waiting t)

private theorem projectUdpHistory_singleton (ev : UdpPullHistoryItem) :
    projectUdpHistory [ev] = (projItem ev).toList := by
  cases ev with
  | up t | lost t => cases t with | record _ | never _ => rfl | answer a => cases a with | inl _ => rfl | inr p => cases p <;> rfl
  | above w => cases w with | call q => cases q <;> rfl | unit | request | refusal => rfl
  | below | offered | unsent | down | deferred | released | failedUp | failed | resolving | waiting => rfl

private theorem downs_project_udp (h : List UdpPullHistoryItem) : downs (projectUdpHistory h) = downs h := by
  induction h with
  | nil => rfl
  | cons ev rest ih =>
    have hf : downs (projItem ev).toList = downs [ev] := by
      cases ev with
      | up t | lost t => cases t with | record _ | never _ => rfl | answer a => cases a with | inl _ => rfl | inr p => cases p <;> rfl
      | above w => cases w with | call q => cases q <;> rfl | unit | request | refusal => rfl
      | below | offered | unsent | down | deferred | released | failedUp | failed | resolving | waiting => rfl
    rw [show ev :: rest = [ev] ++ rest from rfl, projectUdpHistory_append, projectUdpHistory_singleton,
        downs_append, downs_append, hf, ih]

private theorem ups_project_udp_eq (h : List UdpPullHistoryItem) :
    ups (projectUdpHistory h) = (ups h).filterMap projTold := by
  induction h with
  | nil => rfl
  | cons ev rest ih =>
    have hf : ups (projItem ev).toList = (ups [ev]).filterMap projTold := by
      cases ev with
      | up t | lost t => cases t with | record _ | never _ => rfl | answer a => cases a with | inl _ => rfl | inr p => cases p <;> rfl
      | above w => cases w with | call q => cases q <;> rfl | unit | request | refusal => rfl
      | below | offered | unsent | down | deferred | released | failedUp | failed | resolving | waiting => rfl
    rw [show ev :: rest = [ev] ++ rest from rfl, projectUdpHistory_append, projectUdpHistory_singleton,
        ups_append, ups_append, List.filterMap_append, hf, ih]

private theorem tookBelow_project_udp (past rest : List UdpPullHistoryItem) :
    tookBelow Udp.Host.udpResolutionReading (projectUdpHistory past) (projectUdpHistory rest) =
      tookBelow udpPullReading past rest := by
  induction rest generalizing past with
  | nil => rfl
  | cons ev tl ih =>
    have hstep : projectUdpHistory (past ++ [ev]) = projectUdpHistory past ++ (projItem ev).toList := by
      rw [projectUdpHistory_append, projectUdpHistory_singleton]
    rw [show ev :: tl = [ev] ++ tl from rfl, projectUdpHistory_append, projectUdpHistory_singleton]
    cases ev with
    | below _ | unsent _ =>
      dsimp only [projItem, Option.toList, List.singleton_append, tookBelow] at hstep ⊢
      rw [downs_project_udp, ← hstep, ih]; rfl
    | deferred _ | failed _ | waiting _ =>
      dsimp only [projItem, Option.toList, List.singleton_append, tookBelow] at hstep ⊢; rw [← hstep, ih]; rfl
    | up t => cases hpt : projTold t with
      | none => dsimp only [projItem] at hstep ⊢; rw [hpt] at hstep ⊢; dsimp only [Option.map, Option.toList, List.nil_append, tookBelow] at hstep ⊢; rw [List.append_nil] at hstep; rw [← hstep]; exact ih _
      | some _ => dsimp only [projItem] at hstep ⊢; rw [hpt] at hstep ⊢; dsimp only [Option.map, Option.toList, List.singleton_append, tookBelow] at hstep ⊢; rw [← hstep]; exact ih _
    | lost t => cases hpt : projTold t with
      | none => dsimp only [projItem] at hstep ⊢; rw [hpt] at hstep ⊢; dsimp only [Option.map, Option.toList, List.nil_append, tookBelow] at hstep ⊢; rw [List.append_nil] at hstep; rw [← hstep]; exact ih _
      | some _ => dsimp only [projItem] at hstep ⊢; rw [hpt] at hstep ⊢; dsimp only [Option.map, Option.toList, List.singleton_append, tookBelow] at hstep ⊢; rw [← hstep]; exact ih _
    | above w => cases w with
      | call q => cases q with
        | inl _ => dsimp only [projItem, Option.toList, List.singleton_append, tookBelow] at hstep ⊢; rw [← hstep]; exact ih _
        | inr u => cases u; dsimp only [projItem, Option.toList, List.nil_append, tookBelow] at hstep ⊢; rw [List.append_nil] at hstep; rw [← hstep]; exact ih _
      | unit _ _ | request _ | refusal _ => dsimp only [projItem, Option.toList, List.singleton_append, tookBelow] at hstep ⊢; rw [← hstep]; exact ih _
    | offered _ | down _ | released | failedUp _ | resolving _ =>
      dsimp only [projItem, Option.toList, List.singleton_append, tookBelow] at hstep ⊢; rw [← hstep]; exact ih _

private theorem tookAbove_project_udp (past rest : List UdpPullHistoryItem) :
    (tookAbove udpPullReading past rest).filterMap projSumInl =
      tookAbove Udp.Host.udpResolutionReading (projectUdpHistory past) (projectUdpHistory rest) := by
  induction rest generalizing past with
  | nil => rfl
  | cons ev tl ih =>
    have hstep : projectUdpHistory (past ++ [ev]) = projectUdpHistory past ++ (projItem ev).toList := by
      rw [projectUdpHistory_append, projectUdpHistory_singleton]
    rw [show ev :: tl = [ev] ++ tl from rfl, projectUdpHistory_append, projectUdpHistory_singleton]
    cases ev with
    | above w => cases w with
      | unit rq _ | request rq => cases rq
      | call q => cases q with
        | inl _ =>
          dsimp only [projItem, Option.toList, List.singleton_append, tookAbove, List.filterMap_cons, udpPullReading, projSumInl] at hstep ⊢
          congr 1
          · congr 1
            exact (List.filterMap_congr (fun x _ => by cases x with | record _ | never _ => rfl | answer a => cases a with | inl _ => rfl | inr p => cases p <;> rfl)).trans (ups_project_udp_eq past).symm
          · rw [← hstep]; exact ih _
        | inr u => cases u; dsimp only [projItem, Option.toList, List.nil_append, tookAbove, List.filterMap_cons, udpPullReading, projSumInl] at hstep ⊢; rw [List.append_nil] at hstep; rw [← hstep]; exact ih _
      | refusal _ =>
        dsimp only [projItem, Option.toList, List.singleton_append, tookAbove, List.filterMap_cons, udpPullReading, projSumInl] at hstep ⊢
        refine congrArg₂ List.cons (congrArg (fun u => Udp.Host.udpResolutionReading.above u _) ?_) (by rw [← hstep]; exact ih _)
        exact (List.filterMap_congr (fun x _ => by cases x with | record _ | never _ => rfl | answer a => cases a with | inl _ => rfl | inr p => cases p <;> rfl)).trans (ups_project_udp_eq past).symm
    | up t => cases hpt : projTold t with
      | none => dsimp only [projItem] at hstep ⊢; rw [hpt] at hstep ⊢; dsimp only [Option.map, Option.toList, List.nil_append, tookAbove] at hstep ⊢; rw [List.append_nil] at hstep; rw [← hstep]; exact ih _
      | some _ => dsimp only [projItem] at hstep ⊢; rw [hpt] at hstep ⊢; dsimp only [Option.map, Option.toList, List.singleton_append, tookAbove] at hstep ⊢; rw [← hstep]; exact ih _
    | lost t => cases hpt : projTold t with
      | none => dsimp only [projItem] at hstep ⊢; rw [hpt] at hstep ⊢; dsimp only [Option.map, Option.toList, List.nil_append, tookAbove] at hstep ⊢; rw [List.append_nil] at hstep; rw [← hstep]; exact ih _
      | some _ => dsimp only [projItem] at hstep ⊢; rw [hpt] at hstep ⊢; dsimp only [Option.map, Option.toList, List.singleton_append, tookAbove] at hstep ⊢; rw [← hstep]; exact ih _
    | below _ | offered _ | unsent _ | down _ | deferred _ | released | failedUp _ | failed _ | resolving _ | waiting _ =>
      dsimp only [projItem, Option.toList, List.singleton_append, tookAbove] at hstep ⊢; rw [← hstep]; exact ih _

private theorem forall₂_project_udp_up :
    ∀ {xs : List (Told Ab UdpPullAnswer Nr)} {ys : List (Sum (Udp.Host.Up Msg) Bool)},
      List.Forall₂ udpPullReading.up xs ys →
      List.Forall₂ Udp.Host.udpResolutionReading.up (xs.filterMap projTold) (ys.filterMap projSumInl)
  | [], [], .nil => .nil
  | x :: xs, y :: ys, .cons hxy hrest => by
    cases y with
    | inl u => cases x with
      | record _ | never _ => exact .cons hxy (forall₂_project_udp_up hrest)
      | answer a => cases a with
        | inl _ => exact .cons hxy (forall₂_project_udp_up hrest)
        | inr p => cases p with | Up _ => exact .cons hxy (forall₂_project_udp_up hrest) | Taken | Nothing => cases hxy
    | inr b => cases x with
      | record _ | never _ => cases hxy
      | answer a => cases a with
        | inl _ => cases hxy
        | inr p => cases p with
          | Up _ => cases hxy
          | Taken | Nothing => simp only [List.filterMap_cons, projTold, projSumInl]; exact forall₂_project_udp_up hrest

/-- Project `Kept (udpPullForm facts)` down to `Kept (formWithResolution Msg facts)`. -/
theorem kept_project_udp_pull {facts : Udp.Host.Facts}
    {l₀ : List UdpPullEvent} {h : List UdpPullHistoryItem}
    (hKept : Kept (udpPullForm facts) udpPullReading l₀ h) :
    Kept (Udp.Host.formWithResolution Msg facts) Udp.Host.udpResolutionReading
      (udpPullLog l₀) (projectUdpHistory h) := by
  have hBelow : ∀ ls : List UdpPullEvent, (udpPullLog ls).flatMap (Udp.Host.formWithResolution Msg facts).below =
      ls.flatMap (udpPullForm facts).below := fun ls => by
    induction ls with
    | nil => rfl
    | cons e tl ih => cases e with
      | base ev => rw [show udpPullLog (.base ev :: tl) = ev :: udpPullLog tl from rfl, List.flatMap_cons, List.flatMap_cons, ih]; rfl
      | reportPull o => rw [show udpPullLog (.reportPull o :: tl) = udpPullLog tl from rfl, List.flatMap_cons, show (udpPullForm facts).below (.reportPull o) = [] from rfl, List.nil_append, ih]
  have hAbove : ∀ ls : List UdpPullEvent, (ls.flatMap (udpPullForm facts).above).filterMap projSumInl =
      (udpPullLog ls).flatMap (Udp.Host.formWithResolution Msg facts).above := fun ls => by
    induction ls with
    | nil => rfl
    | cons e tl ih => cases e with
      | base ev =>
        rw [show udpPullLog (.base ev :: tl) = ev :: udpPullLog tl from rfl, List.flatMap_cons, List.flatMap_cons,
            List.filterMap_append, ih, show (udpPullForm facts).above (.base ev) = ((Udp.Host.formWithResolution Msg facts).above ev).map Sum.inl from rfl,
            List.filterMap_map]
        have hf : (@projSumInl Udp.Host.Call Unit) ∘ Sum.inl = some := rfl
        rw [hf, List.filterMap_some]
      | reportPull o =>
        rw [show udpPullLog (.reportPull o :: tl) = udpPullLog tl from rfl, List.flatMap_cons,
            show (udpPullForm facts).above (.reportPull o) = [.inr ()] from rfl, List.singleton_append,
            List.filterMap_cons, show projSumInl (.inr () : Sum Udp.Host.Call Unit) = none from rfl, ih]
  have hUp : ∀ ls : List UdpPullEvent, ((udpPullForm facts).madeUp ls).filterMap projSumInl =
      (Udp.Host.formWithResolution Msg facts).madeUp (udpPullLog ls) := fun ls => by
    induction ls with
    | nil => rfl
    | cons e tl ih => cases e with
      | base ev =>
        change (((udpPullForm facts).up (.base ev) ++ (udpPullForm facts).madeUp tl).filterMap projSumInl) = _
        rw [show udpPullLog (.base ev :: tl) = ev :: udpPullLog tl from rfl, List.filterMap_append, ih]
        change ((((Udp.Host.formWithResolution Msg facts).up ev).map Sum.inl).filterMap projSumInl) ++ _ = _
        rw [List.filterMap_map]; have hf : (@projSumInl (Udp.Host.Up Msg) Bool) ∘ Sum.inl = some := rfl; rw [hf, List.filterMap_some]; rfl
      | reportPull o =>
        change (((udpPullForm facts).up (.reportPull o) ++ (udpPullForm facts).madeUp tl).filterMap projSumInl) = _
        rw [show udpPullLog (.reportPull o :: tl) = udpPullLog tl from rfl]
        cases o with
        | none => rw [show (udpPullForm facts).up (.reportPull none) = [] from rfl, List.nil_append, ih]
        | some b => rw [show (udpPullForm facts).up (.reportPull (some b)) = [.inr b] from rfl, List.singleton_append, List.filterMap_cons, show projSumInl (.inr b : Sum (Udp.Host.Up Msg) Bool) = none from rfl, ih]
  have hDown : ∀ ls : List UdpPullEvent, (udpPullLog ls).flatMap (Udp.Host.formWithResolution Msg facts).down =
      ls.flatMap (udpPullForm facts).down := fun ls => by
    induction ls with
    | nil => rfl
    | cons e tl ih => cases e with
      | base ev => rw [show udpPullLog (.base ev :: tl) = ev :: udpPullLog tl from rfl, List.flatMap_cons, List.flatMap_cons, ih]; rfl
      | reportPull o => rw [show udpPullLog (.reportPull o :: tl) = udpPullLog tl from rfl, List.flatMap_cons, show (udpPullForm facts).down (.reportPull o) = [] from rfl, List.nil_append, ih]
  refine ⟨hKept.allowed, ?_, ?_, ?_, ?_⟩
  · rw [hBelow, hKept.below, ← tookBelow_project_udp [] h]; rfl
  · rw [← hAbove, hKept.above, tookAbove_project_udp [] h]; rfl
  · rw [ups_project_udp_eq, ← hUp]; exact forall₂_project_udp_up hKept.up
  · rw [downs_project_udp]; change List.Forall₂ Udp.Host.udpResolutionReading.down (downs h)
      ((udpPullLog l₀).flatMap (Udp.Host.formWithResolution Msg facts).down); rw [hDown]; exact hKept.down

/-- Lossless recovery of exact `UdpReportPullRel` on unchanged configuration. -/
theorem UdpConfiguredRel.to_udpReportPullRel_of_initial
    {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : UdpState} {l₀ : List UdpPullEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (rel : UdpConfiguredRel mem c₀ facts₀ n s (l₀.map UdpConfiguredEvent.pull) h q tagged)
    (hSynced : UdpSizeMode mem c₀ s q.res (ups (projectUdpHistory h)) n tagged)
    (hNotUnfit : s.send_error = none ∨ s.send_error_at ≠ UNFIT)
    (hSlot : q.res.ReportSlotSound) : UdpReportPullRel mem c₀ facts₀ n s l₀ h := by
  have body : UdpSizeNormalBody mem c₀ s q.res (ups (projectUdpHistory h)) n tagged := by
    cases hSynced with
    | normal _ b => exact b
    | unfit _ err atU _ _ _ _ => cases hNotUnfit with | inl h0 => rw [err] at h0; cases h0 | inr hne => exact (hne atU).elim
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
    · have hb := rel.kept.below; rwa [flatMap_map_cfgPull (udpPullForm facts₀).below _ (fun _ => rfl)] at hb
    · have ha := rel.kept.above; rwa [flatMap_map_cfgPull (udpPullForm facts₀).above _ (fun _ => rfl)] at ha
    · have hu := rel.kept.up; change List.Forall₂ udpPullReading.up (ups h) ((l₀.map UdpConfiguredEvent.pull).flatMap _) at hu
      rwa [flatMap_map_cfgPull (udpPullForm facts₀).up _ (fun _ => rfl)] at hu
    · have hd := rel.kept.down; change List.Forall₂ udpPullReading.down (downs h) ((l₀.map UdpConfiguredEvent.pull).flatMap _) at hd
      rwa [flatMap_map_cfgPull (udpPullForm facts₀).down _ (fun _ => rfl)] at hd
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
    change UdpSizeMode mem (cfgWithLive c₀ (q.toConfig c₀).live) s q.res _ n tagged
    rw [show (q.toConfig c₀).live = q.appliedSizes.map (fun p => (UdpLiveCfg.ofCfg c₀).withSizes p.1 p.2) from rfl, hCfgEq]
    exact rel.mode)⟩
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
    (hSynced : UdpSizeMode mem (cfgWithLive c₀ q.live) s q.res (ups (projectUdpHistory h)) n tagged)
    (hv4 : v4 = (cfgWithLive c₀ q.live).s4) (hv6 : v6 = (cfgWithLive c₀ q.live).s6)
    (haddrs : UdpEffect.ReadsAs mem.AddressListInst addrs (cfgWithLive c₀ q.live).addrs) :
    UdpConfiguredRel mem c₀ facts₀ n { s with source4 := v4, source6 := v6, addresses := addrs } l h q tagged := by
  refine ⟨rel.run, rel.kept, .synced ?_⟩
  cases hSynced with
  | normal hNotUnfit b =>
    exact .normal hNotUnfit { b with sim := { b.sim with config :=
      { b.sim.config with source4 := hv4, source6 := hv6, addresses := haddrs } } }
  | unfit st hErr hAt hNoIp hAg hQm b =>
    exact .unfit st hErr hAt hNoIp hAg hQm { b with sim := { b.sim with config :=
      { b.sim.config with source4 := hv4, source6 := hv6, addresses := haddrs } } }

/-- Staging a valid live source update from `.synced` into `.pendingCheck`, preserving `UdpSizeMode`. -/
theorem UdpConfiguredRel.set_sources_pending
    {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : UdpState} {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {v4 : U32} {v6 : U128} {addrs : Addr}
    {targetAddrs : UdpEffect.AddressLists}
    (rel : UdpConfiguredRel mem c₀ facts₀ n s l h q tagged)
    (hSynced : UdpSizeMode mem (cfgWithLive c₀ q.live) s q.res (ups (projectUdpHistory h)) n tagged)
    (hReads : UdpEffect.ReadsAs mem.AddressListInst addrs targetAddrs)
    (hOk : CfgOk { cfgWithLive c₀ q.live with s4 := UdpEffect.source4Of v4 targetAddrs, s6 := v6, addrs := targetAddrs })
    (hCompat : QueueSourcesCompatible
      { cfgWithLive c₀ q.live with s4 := UdpEffect.source4Of v4 targetAddrs, s6 := v6, addrs := targetAddrs } q.res.udp) :
    UdpConfiguredRel mem c₀ facts₀ n { s with source4 := v4, source6 := v6, addresses := addrs } l h q tagged := by
  let s' : UdpState := { s with source4 := v4, source6 := v6, addresses := addrs }
  have hRestore : { s' with source4 := s.source4, source6 := s.source6, addresses := s.addresses } = s := by cases s; rfl
  refine ⟨rel.run, rel.kept, .pendingCheck
    ⟨v4, v6, addrs, s.source4, s.source6, s.addresses, targetAddrs, rfl, rfl, rfl, hReads, hOk, hCompat⟩
    (by rw [hRestore]; exact hSynced)⟩

end OrthogonalRelationAndEmbeddings

#print axioms factsWithLive_eq_self
#print axioms factsWithLive_coherent
#print axioms effectiveConfigFacts_coherent
#print axioms effectiveConfigFacts_sendFacts
#print axioms udpConfiguredForm_lift_pull
#print axioms udpConfiguredForm_configure_step
#print axioms static_facts_blocks_source_change
#print axioms unsendable_removed_source_doesNotFit_conflict
#print axioms primary_source_change_blocks_unspecified_queued_send
#print axioms consecutive_set_sizes_unfit_conflict
#print axioms queueSourcesCompatible_nil
#print axioms queueSourcesCompatible_of_subset
#print axioms queueSourcesCompatible_of_same_sources
#print axioms UdpConfiguredRel.count_eq
#print axioms UdpConfiguredRel.of_udpReportPullRel
#print axioms kept_project_udp_pull
#print axioms UdpConfiguredRel.to_udpReportPullRel_of_initial
#print axioms UdpConfiguredRel.of_udpSizeStateRel
#print axioms UdpConfiguredRel.set_sources_same
#print axioms UdpConfiguredRel.set_sources_pending

end StackGlue.Poll
