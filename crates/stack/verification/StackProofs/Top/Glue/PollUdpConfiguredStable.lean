import StackProofs.Top.Glue.PollUdpConfiguredBody
import StackProofs.Top.Glue.PollUdpRetainedBundleRecovery

/-! # The UDP layer between two syncs, over the settings of now

`UdpConfiguredStable` is the retained state whose log is one of the configured form: the source of
every queued send that fits is the one `rfc/udp` picks for it under the settings of now. A queued send
that no longer fits waits for its turn and is refused then.

Not covered: the link takes 1500 octets and the host has 10.0.0.1; a socket queues 1,400
octets; the link takes 1279 and the host has 10.0.0.9 instead; the link takes 1500 again. The
datagram stays queued, fits again, and its source is no longer one the settings give.

Every step of the layer that changes no setting is proved on the retained state
(`PollUdpRetainedBundle*`); `UdpConfiguredStable.went` carries it over. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section ConfiguredStableCore

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsSt (mem : memory.Memory UM U P Rows Addr) := mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- The layer between two syncs: the run and the history of the configured form, the table of the
retained state, and for every queued send that fits a reported source that suits the settings of now.

Not covered: the link takes 1500 octets and the host has 10.0.0.1; a socket queues 1,400
octets; the link takes 1279 and the host has 10.0.0.9 instead; the link takes 1500 again. The
datagram stays queued, fits again, and its source is no longer one the settings give. There
`sources` fails. -/
structure UdpConfiguredStable (mem : memory.Memory UM U P Rows Addr)
    (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize)
    (s : UdpState) (l : List UdpConfiguredEvent) (h : List UdpPullHistoryItem)
    (q : RunWithConfig) (tagged : List (Usize × Udp.Host.PendingSend)) : Prop where
  run : Rfc.Runs (udpConfiguredInit facts₀) (UdpConfiguredEvent.step facts₀ c₀) l q
  kept : Kept (udpConfiguredForm facts₀ c₀) udpPullReading l h
  body : RetainedUdpNormalBody mem (cfgWithLive c₀ q.live) s q.res (ups (projectUdpHistory h)) n tagged
  slotSound : q.res.ReportSlotSound
  sources : FittingQueueSourcesCompatible (cfgWithLive c₀ q.live) q.res.udp

/-- Existential steady-state relation for `MeetsRfc` and `ParametricJoinedBundle.m₄`. -/
def UdpConfiguredStableRel (mem : memory.Memory UM U P Rows Addr)
    (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize)
    (s : UdpState) (l : List UdpConfiguredEvent) (h : List UdpPullHistoryItem) : Prop :=
  ∃ q tagged, UdpConfiguredStable mem c₀ facts₀ n s l h q tagged

/-- When every queued send fits, all of them have the source the settings of now give. -/
theorem UdpConfiguredStable.toConfiguredRel {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s : UdpState}
    {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (st : UdpConfiguredStable mem c₀ facts₀ n s l h q tagged)
    (fits : ∀ t ∈ q.res.udp.sending,
      Udp.Host.SendFits (sendFactsOf (cfgWithLive c₀ q.live) [] [] t.req) t.req) :
    UdpConfiguredRel mem c₀ facts₀ n s l h q tagged :=
  ⟨st.run, st.kept, .synced (st.body.toSizeNormalBody st.sources.suit fits)⟩

theorem UdpConfiguredStable.count_eq {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s : UdpState}
    {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (st : UdpConfiguredStable mem c₀ facts₀ n s l h q tagged) :
    (uRowsSt mem).count s.rows = ok n :=
  st.body.count

theorem UdpConfiguredStable.clear_too_big {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s : UdpState}
    {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (st : UdpConfiguredStable mem c₀ facts₀ n s l h q tagged) :
    UdpConfiguredStable mem c₀ facts₀ n { s with too_big := none } l h q tagged :=
  { st with body := st.body.clear_too_big }

theorem UdpConfiguredStableRel.kept {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s : UdpState}
    {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    (rel : UdpConfiguredStableRel mem c₀ facts₀ n s l h) :
    Kept (udpConfiguredForm facts₀ c₀) udpPullReading l h :=
  let ⟨_, _, st⟩ := rel; st.kept

theorem UdpConfiguredStableRel.clear_too_big {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s : UdpState}
    {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    (rel : UdpConfiguredStableRel mem c₀ facts₀ n s l h) :
    UdpConfiguredStableRel mem c₀ facts₀ n { s with too_big := none } l h :=
  let ⟨q, tagged, st⟩ := rel; ⟨q, tagged, st.clear_too_big⟩

/-- `udpConfiguredForm` carries no timestamps, so `latest` is always `0`. -/
theorem udpConfiguredForm_latest (facts₀ : Udp.Host.Facts) (c₀ : Cfg) (l : List UdpConfiguredEvent) :
    (udpConfiguredForm facts₀ c₀).latest l = 0 := by
  induction l with
  | nil => rfl
  | cons _ rest ih => change max 0 ((udpConfiguredForm facts₀ c₀).latest rest) = 0; rw [ih]; rfl

/-- Every event list in `udpConfiguredForm` trivially satisfies `At`. -/
theorem udpConfiguredForm_at (facts₀ : Udp.Host.Facts) (c₀ : Cfg) (t : Nat) (es : List UdpConfiguredEvent) :
    (udpConfiguredForm facts₀ c₀).At t es :=
  fun _ _ _ ht => nomatch ht

/-- The clock of either form reads the caller's time alone. -/
theorem udpConfiguredForm_clock (facts₀ : Udp.Host.Facts) (c₀ : Cfg) (l : List UdpConfiguredEvent) (now : U64) :
    (udpConfiguredForm facts₀ c₀).clock l now =
      (retainedUdpForm facts₀ c₀).clock (l.map RetainedUdpEvent.configured) now := by
  unfold Machines.Rfc.clock
  rw [udpConfiguredForm_latest, retainedUdpForm_latest]

/-- The state is a retained one, with the same log. -/
theorem RetainedUdpBundleState.of_configuredStable {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s : UdpState}
    {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (st : UdpConfiguredStable mem c₀ facts₀ n s l h q tagged) :
    RetainedUdpBundleState mem c₀ facts₀ n s (l.map RetainedUdpEvent.configured) h q tagged :=
  let ⟨run, kept⟩ := udpConfiguredForm_lift_retained st.run st.kept
  ⟨run, kept, st.body, st.slotSound⟩

theorem UdpConfiguredStableRel.toRetained {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s : UdpState}
    {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    (rel : UdpConfiguredStableRel mem c₀ facts₀ n s l h) :
    RetainedUdpBundleRel mem c₀ facts₀ n s (l.map RetainedUdpEvent.configured) h :=
  let ⟨q, tagged, st⟩ := rel; ⟨q, tagged, .of_configuredStable st⟩

/-- A retained state whose log is one of the configured form, and whose sources suit the settings. -/
theorem UdpConfiguredStable.of_projects {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s : UdpState}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (st : RetainedUdpBundleState mem c₀ facts₀ n s l h q tagged)
    (projects : ∀ e ∈ l, RetainedEventProjects e)
    (sources : FittingSourcesSuit (cfgWithLive c₀ q.live) q.res.udp.sending) :
    UdpConfiguredStable mem c₀ facts₀ n s (l.map RetainedUdpEvent.toConfigured) h q tagged :=
  let ⟨run, kept⟩ := retainedUdpForm_project_to_configured st.run st.kept projects
  ⟨run, kept, st.body, st.slotSound, fun p queued fits =>
    let ⟨a, told⟩ := st.body.reported queued
    ⟨a, told, sources p queued fits a told⟩⟩

/-- A log of the configured form, then the two settings of a sync: the sizes, and the sources after it. -/
theorem UdpConfiguredStable.of_synced {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s : UdpState} {sized lv : UdpLiveCfg}
    {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (st : RetainedUdpBundleState mem c₀ facts₀ n s
      (l.map RetainedUdpEvent.configured ++ [.configured (.configure sized), .refresh lv]) h q tagged)
    (sources : FittingSourcesSuit (cfgWithLive c₀ q.live) q.res.udp.sending) :
    UdpConfiguredStable mem c₀ facts₀ n s (l ++ [.configure sized] ++ [.configure lv]) h q tagged := by
  have configured := UdpConfiguredStable.of_projects st (by
    intro e inside
    rcases List.mem_append.mp inside with old | new
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp old; trivial
    · rcases List.mem_cons.mp new with rfl | new
      · trivial
      · obtain rfl := List.mem_singleton.mp new; trivial) sources
  simpa [List.map_map, Function.comp_def, RetainedUdpEvent.toConfigured] using configured

/-- Settings with the same defaults and no address less, under which no queued send fits that did not
fit before, suit the queued sends that fit. -/
theorem UdpConfiguredStable.fitting_compatible {mem : memory.Memory UM U P Rows Addr}
    {c₀ c' : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s : UdpState}
    {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (st : UdpConfiguredStable mem c₀ facts₀ n s l h q tagged)
    (hs4 : c'.s4 = (cfgWithLive c₀ q.live).s4) (hs6 : c'.s6 = (cfgWithLive c₀ q.live).s6)
    (hosts : ∀ a, a ∈ hostAddressesOf (cfgWithLive c₀ q.live) → a ∈ hostAddressesOf c')
    (fits : ∀ p ∈ q.res.udp.sending, Udp.Host.SendFits (sendFactsOf c' [] [] p.req) p.req →
      Udp.Host.SendFits (sendFactsOf (cfgWithLive c₀ q.live) [] [] p.req) p.req) :
    FittingQueueSourcesCompatible c' q.res.udp := by
  intro p queued now
  obtain ⟨a, told, suits⟩ := st.sources p queued (fits p queued now)
  exact ⟨a, told, SourceSuits.of_settings hs4 hs6 hosts suits⟩

/-- **A retained step that changes no setting, from this state, leads to this state again.** `base`:
the step takes and completes no send, or the send facts are those of the configuration. -/
theorem UdpConfiguredStable.went {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s : UdpState}
    {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (st : UdpConfiguredStable mem c₀ facts₀ n s l h q tagged)
    {next : UdpState} {es : List RetainedUdpEvent} {h' : List UdpPullHistoryItem} {q' : RunWithConfig}
    {tagged' : List (Usize × Udp.Host.PendingSend)}
    (after : RetainedUdpBundleState mem c₀ facts₀ n next (l.map RetainedUdpEvent.configured ++ es) h' q' tagged')
    (base : (∀ e ∈ es, e.Plain) ∨ facts₀.sendFacts = sendFactsOf c₀)
    (went : Rfc.Runs (· = q) (RetainedUdpEvent.step facts₀ c₀) es q' ∧ ∀ e ∈ es, e.SizeFirst) :
    UdpConfiguredStable mem c₀ facts₀ n next (l ++ es.map RetainedUdpEvent.toConfigured) h' q' tagged' := by
  obtain ⟨projects, _, sources⟩ := RetainedUdpEvent.went_projects base st.body.config.cfg_ok st.sources.suit went
  have all : ∀ e ∈ l.map RetainedUdpEvent.configured ++ es, RetainedEventProjects e := by
    intro e inside
    rcases List.mem_append.mp inside with old | new
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp old; trivial
    · exact projects e new
  have stable := UdpConfiguredStable.of_projects after all sources
  have kept : (l.map RetainedUdpEvent.configured).map RetainedUdpEvent.toConfigured = l := by
    simp [List.map_map, Function.comp_def, RetainedUdpEvent.toConfigured]
  rwa [List.map_append, kept] at stable

/-- `went` for steps that take and complete no send. -/
theorem UdpConfiguredStable.went_plain {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s : UdpState}
    {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (st : UdpConfiguredStable mem c₀ facts₀ n s l h q tagged)
    {next : UdpState} {es : List RetainedUdpEvent} {h' : List UdpPullHistoryItem} {q' : RunWithConfig}
    {tagged' : List (Usize × Udp.Host.PendingSend)}
    (after : RetainedUdpBundleState mem c₀ facts₀ n next (l.map RetainedUdpEvent.configured ++ es) h' q' tagged')
    (went : Rfc.Runs (· = q) (RetainedUdpEvent.step facts₀ c₀) es q' ∧ ∀ e ∈ es, e.Plain) :
    UdpConfiguredStable mem c₀ facts₀ n next (l ++ es.map RetainedUdpEvent.toConfigured) h' q' tagged' :=
  st.went after (.inl went.2) (RetainedUdpEvent.went_plain went)

/-- `went` for a call that makes no RFC event. -/
theorem UdpConfiguredStable.unchanged {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s : UdpState}
    {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (st : UdpConfiguredStable mem c₀ facts₀ n s l h q tagged)
    {next : UdpState} {h' : List UdpPullHistoryItem}
    (after : RetainedUdpBundleState mem c₀ facts₀ n next (l.map RetainedUdpEvent.configured) h' q tagged) :
    UdpConfiguredStable mem c₀ facts₀ n next l h' q tagged := by
  simpa using st.went_plain (es := []) (by simpa using after) (RetainedUdpEvent.went_none q)

/-- Every state is `Recoverable` in `udpConfiguredForm` at any time `now`: what is queued goes out or is
refused, and what is owed is handed up, under the settings of now. -/
theorem UdpConfiguredStable.recoverable {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s : UdpState}
    {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (st : UdpConfiguredStable mem c₀ facts₀ n s l h q tagged)
    (hSendFacts : facts₀.sendFacts = sendFactsOf c₀) (now : Nat) :
    (udpConfiguredForm facts₀ c₀).Recoverable l now := by
  obtain ⟨es, q', went, own, sent, told⟩ := (RetainedUdpBundleState.of_configuredStable st).drains hSendFacts
  obtain ⟨projects, _, _⟩ :=
    RetainedUdpEvent.went_projects (.inr hSendFacts) st.body.config.cfg_ok st.sources.suit went
  refine ⟨es.map RetainedUdpEvent.toConfigured, ?_, (fun _ _ _ ht => nomatch ht), q',
    RetainedUdpEvent.went_toConfigured st.run went.1 projects, sent, told⟩
  intro e inside
  obtain ⟨e', inside', rfl⟩ := List.mem_map.mp inside
  exact ⟨(RetainedUdpEvent.toConfigured_below facts₀ c₀ e').trans (own e' inside').1,
    (RetainedUdpEvent.toConfigured_above facts₀ c₀ e').trans (own e' inside').2⟩

/-- Immediate `OnTime` discharge from post-step `UdpConfiguredStable`. -/
theorem UdpConfiguredStable.onTime {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s' : UdpState}
    {l es : List UdpConfiguredEvent} {h' : List UdpPullHistoryItem}
    {q' : RunWithConfig} {tagged' : List (Usize × Udp.Host.PendingSend)}
    (st' : UdpConfiguredStable mem c₀ facts₀ n s' (l ++ es) h' q' tagged')
    (hSendFacts : facts₀.sendFacts = sendFactsOf c₀) (t0 t1 : Nat) :
    OnTime (udpConfiguredForm facts₀ c₀) l es t0 t1 :=
  fun _ => st'.recoverable hSendFacts t0

/-- Record an upper-layer refusal (`.above (.refusal reason)`) on `UdpConfiguredStable`. -/
theorem UdpConfiguredStable.upper_refusal {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s : UdpState}
    {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (st : UdpConfiguredStable mem c₀ facts₀ n s l h q tagged) (reason : Ur) :
    UdpConfiguredStable mem c₀ facts₀ n s
      (l ++ [.pull (.base (.ordinary .upperRefusal))])
      (h ++ [.above (.refusal reason)]) q tagged :=
  let ⟨after, went⟩ := (RetainedUdpBundleState.of_configuredStable st).upper_refusal reason
  st.went_plain after went

end ConfiguredStableCore

#print axioms UdpConfiguredStable.toConfiguredRel
#print axioms UdpConfiguredStable.went
#print axioms UdpConfiguredStable.recoverable
#print axioms UdpConfiguredStable.upper_refusal

end StackGlue.Poll
