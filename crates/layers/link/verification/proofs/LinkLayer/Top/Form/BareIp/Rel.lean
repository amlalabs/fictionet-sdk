import LinkLayer.Effect.Discovery.Install
import LinkLayer.Step.BareIp
import LinkLayer.Top.Form.BareIp.Request
import LinkLayer.Top.Form.Finish

/-! # The relation of a bare IP link and its log

`BareIpConfigRel c₀` ties a link on the IP medium to a log of `linkConfigRfc c₀`. The ARP table may hold
what the user taught; no call reads it. `Link.new` starts in it, and the setters keep it. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerNdCore LinkLayerNdWire LinkLayerProgress LinkLayerBareIp LinkDriven

set_option autoImplicit false

namespace LinkLayerForm

variable {lm : _root_.Link.Calls.LinkMemory}

variable {ahead : Prop}

/-! ## Evolving bare-IP relation, constructor applicability, and readbacks -/

/-- Witnessed body of `BareIpConfigRel` for a bare-IP (`Medium.Ip`) Link at
evolving RFC state `cs`. -/
structure BareIpConfigRelBody (c₀ : _root_.Link.Calls.Config)
    (s : lm.State) (l : List LinkConfigEv) (h : LinkCrossed)
    (cs : LinkConfigState) (ahead : Prop := False) : Prop where
  runs : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs
  kept : Machines.Calls.Kept (linkConfigRfc c₀) _root_.Link.Calls.linkReading l h
  inv : BareIpInv (ahead := ahead) (effectiveConfig c₀ cs) s cs.state
  used_le : s.neighbours_used.val ≤ s.neighbours.val.length

/-- Evolving bare-IP Link relation over `linkConfigRfc c₀`. With `ahead` the log may be at a later time than the
link was told. -/
def BareIpLogRel (ahead : Prop) (c₀ : _root_.Link.Calls.Config)
    (s : lm.State) (l : List LinkConfigEv) (h : LinkCrossed) : Prop :=
  ∃ cs : LinkConfigState, BareIpConfigRelBody (ahead := ahead) c₀ s l h cs

/-- The native link and the log have the same clock. -/
abbrev BareIpConfigRel (c₀ : _root_.Link.Calls.Config) : lm.State → List LinkConfigEv → LinkCrossed → Prop :=
  BareIpLogRel False c₀

/-- Keep the same state and log while allowing the next log event to advance time. -/
theorem BareIpLogRel.to_ahead {c₀ : _root_.Link.Calls.Config} {s : lm.State} {l : List LinkConfigEv}
    {h : LinkCrossed} (rel : BareIpLogRel ahead c₀ s l h) : BareIpLogRel True c₀ s l h :=
  rel.imp fun _ body => { body with inv := body.inv.to_ahead }

/-- A relation at one clock is one at any lag. -/
theorem BareIpConfigRel.to_log {c₀ : _root_.Link.Calls.Config} {s : lm.State} {l : List LinkConfigEv}
    {h : LinkCrossed} (rel : BareIpConfigRel c₀ s l h) : BareIpLogRel ahead c₀ s l h :=
  rel.imp fun _ body =>
    { body with inv := { body.inv with clock := ⟨body.inv.clock.1, .inr body.inv.clock_eq⟩ } }

private theorem bareConfig_forall₂_append {α β : Type} {R : α → β → Prop} {a₁ a₂ : List α} {b₁ b₂ : List β}
    (h₁ : List.Forall₂ R a₁ b₁) (h₂ : List.Forall₂ R a₂ b₂) :
    List.Forall₂ R (a₁ ++ a₂) (b₁ ++ b₂) := by
  induction h₁ with
  | nil => simpa using h₂
  | cons hab _ ih => exact .cons hab ih

private theorem bareConfigKept_of_normal {c₀ : _root_.Link.Calls.Config}
    {l : List _root_.Link.Calls.Ev} {h : LinkCrossed}
    (hkept : Machines.Calls.Kept (_root_.Link.Calls.rfc c₀) _root_.Link.Calls.linkReading l h) :
    Machines.Calls.Kept (linkConfigRfc c₀) _root_.Link.Calls.linkReading (l.map LinkConfigEv.normal) h := by
  obtain ⟨q, hrun⟩ := hkept.allowed
  refine
    { allowed := ⟨⟨c₀.station.ipv4Broadcasts, .ofConfig c₀, q⟩, linkConfigRuns_of_normal hrun⟩
      below := by simpa [linkConfigRfc, Machines.Rfc.ofSteps, List.flatMap_map] using hkept.below
      above := by simpa [linkConfigRfc, Machines.Rfc.ofSteps, List.flatMap_map] using hkept.above
      up := by simpa [linkConfigRfc, Machines.Rfc.ofSteps, Machines.Rfc.madeUp, List.flatMap_map] using hkept.up
      down := by simpa [linkConfigRfc, Machines.Rfc.ofSteps, Machines.Rfc.madeDown, List.flatMap_map] using hkept.down }

/-- Lift any reachable static `BareIpRel c₀` state carrying the explicit
bound on its ARP rows into `BareIpLogRel False c₀`. -/
theorem BareIpLogRel.of_bareIpRel {c₀ : _root_.Link.Calls.Config}
    {s : lm.State} {l : List _root_.Link.Calls.Ev} {h : LinkCrossed}
    (rel : BareIpRel c₀ s l h) (used_le : s.neighbours_used.val ≤ s.neighbours.val.length) :
    BareIpLogRel False c₀ s (l.map LinkConfigEv.normal) h := by
  obtain ⟨q, hrun, hkept, inv⟩ := rel
  have heff : effectiveConfig c₀ ⟨c₀.station.ipv4Broadcasts, .ofConfig c₀, q⟩ = c₀ := effectiveConfig_start c₀ q
  exact ⟨⟨c₀.station.ipv4Broadcasts, .ofConfig c₀, q⟩,
    { runs := linkConfigRuns_of_normal hrun
      kept := bareConfigKept_of_normal hkept
      inv := by rwa [heff]
      used_le }⟩

/-- Constructor applicability: `Link.new` on `Medium.Ip` directly establishes
`BareIpLogRel False` with zero extra premises. -/
theorem new_ok_bareIpConfigRel (config : memory.Config) (arenas : lm.Arenas)
    (address : Std.Array U8 6#usize) (sources : Sources)
    (deviceMtu : U32) (s₀ : lm.State) (routerPlaces noticePlaces : Nat)
    (hnew : Link.new lm.mem config arenas .Ip address sources deviceMtu = ok (some s₀)) :
    BareIpLogRel False (_root_.Link.Calls.linkLayerConfig address sources.nd true
      nd.sample_from KEEP_MS config.unreachable_ms config.upward_notices
      nd.REACHABLE_TIME_MS routerPlaces noticePlaces deviceMtu) s₀ [] [] := by
  have hrel := new_ok_bare_ip_rel config arenas address sources deviceMtu s₀ routerPlaces noticePlaces hnew
  have hunused : s₀.neighbours_used = 0#usize := by
    match LinkEffect.link_new_to_run lm.mem config arenas .Ip address sources deviceMtu _ hnew with
    | .created (fields := fields) .. => exact fields.neighboursUsedEq
  simpa using BareIpLogRel.of_bareIpRel hrel (by rw [hunused]; exact Nat.zero_le _)

theorem BareIpLogRel.medium_eq {c₀ : _root_.Link.Calls.Config}
    {s : lm.State} {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : BareIpLogRel ahead c₀ s l h) : s.medium = .Ip := by
  obtain ⟨_, body⟩ := rel; exact body.inv.medium

theorem BareIpLogRel.neighbours_used_le {c₀ : _root_.Link.Calls.Config}
    {s : lm.State} {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : BareIpLogRel ahead c₀ s l h) : s.neighbours_used.val ≤ s.neighbours.val.length := by
  obtain ⟨_, body⟩ := rel; exact body.used_le

/-- Readback of medium and BOTH outgoing Link MTUs (`s.device_mtu`,
`s.nd.link_mtu`, and `LinkEffect.sendMtu`) from `BareIpConfigRel`. -/
theorem BareIpLogRel.outgoing_mtus {c₀ : _root_.Link.Calls.Config}
    {s : lm.State} {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : BareIpLogRel ahead c₀ s l h) :
    s.medium = .Ip ∧
    s.device_mtu.val = c₀.deviceMtu ∧
    s.device_mtu.val = c₀.station.deviceMtu ∧
    s.nd.link_mtu = s.device_mtu ∧
    (∀ hop, LinkEffect.sendMtu s hop = s.device_mtu) ∧
    s.device_mtu.val ≤ 65535 := by
  obtain ⟨_, body⟩ := rel
  refine ⟨body.inv.medium, body.inv.device_mtu_eq.1.symm, body.inv.device_mtu_eq.2.symm,
    body.inv.s_mtu, ?_, body.inv.device_mtu_le⟩
  intro hop; cases hop <;> simp [LinkEffect.sendMtu, body.inv.s_mtu]

/-- Both outgoing Link MTUs (`s.device_mtu` and `s.nd.link_mtu`) stay equal to
the initial link's `device_mtu` along any `BareIpConfigRel` run. -/
theorem BareIpLogRel.mtu_eq_start {c₀ : _root_.Link.Calls.Config}
    {s₀ s : lm.State} {l : List LinkConfigEv} {h : LinkCrossed}
    (start : BareIpLogRel ahead c₀ s₀ [] []) (live : BareIpLogRel ahead c₀ s l h) :
    s.device_mtu = s₀.device_mtu ∧ s.nd.link_mtu = s₀.device_mtu := by
  obtain ⟨_, hD0, _, _, _, _⟩ := start.outgoing_mtus
  obtain ⟨_, hD, _, hL, _, _⟩ := live.outgoing_mtus
  have hEq : s.device_mtu = s₀.device_mtu := UScalar.eq_of_val_eq (hD.trans hD0.symm)
  exact ⟨hEq, hL.trans hEq⟩

/-- The clock of a link told of all time that passed is the log's. -/
theorem BareIpLogRel.now_eq_latest {c₀ : _root_.Link.Calls.Config}
    {s : lm.State} {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : BareIpLogRel False c₀ s l h) :
    s.now.val = (linkConfigRfc c₀).latest l := by
  obtain ⟨_, body⟩ := rel
  rw [← body.inv.clock_eq]
  exact linkConfigRuns_clock_eq_latest body.runs

/-- The clock of a link is not past the log's. -/
theorem BareIpLogRel.now_le_latest {c₀ : _root_.Link.Calls.Config}
    {s : lm.State} {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : BareIpLogRel ahead c₀ s l h) :
    s.now.val ≤ (linkConfigRfc c₀).latest l := by
  obtain ⟨_, body⟩ := rel
  exact body.inv.clock.1.trans_eq (linkConfigRuns_clock_eq_latest body.runs)

theorem BareIpConfigRelBody.log_clock_eq_max {c₀ : _root_.Link.Calls.Config}
    {s : lm.State} {l : List LinkConfigEv} {h : LinkCrossed} {cs : LinkConfigState}
    (body : BareIpConfigRelBody (ahead := ahead) c₀ s l h cs) (now : U64) :
    (linkConfigRfc c₀).clock l now = max cs.state.arp.clock (min now.val (U64.max - 1)) := by
  simp only [Machines.Rfc.clock, Machines.callTime, ← linkConfigRuns_clock_eq_latest body.runs]
  omega

theorem BareIpConfigRelBody.clock_eq_max {c₀ : _root_.Link.Calls.Config}
    {s : lm.State} {l : List LinkConfigEv} {h : LinkCrossed} {cs : LinkConfigState}
    (body : BareIpConfigRelBody c₀ s l h cs) (now : U64) :
    (linkConfigRfc c₀).clock l now = max s.now.val (min now.val (U64.max - 1)) := by
  simp only [Machines.Rfc.clock, Machines.callTime,
    ← linkConfigRuns_clock_eq_latest body.runs, body.inv.clock_eq]
  omega

private theorem bareConfig_drain_owedUp {c : _root_.Link.Calls.Config} (bare : c.bareIp = true) :
    ∀ (us : List _root_.Link.Calls.Up) (q : _root_.Link.Calls.State),
      q.nd.owedUp = us →
      ∃ q',
        Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c)
          (us.map (fun u => .up u none)) q' ∧
        q' = { q with nd := { q.nd with owedUp := [] } } := by
  intro us
  induction us with
  | nil =>
    intro q hup
    refine ⟨q, .nil rfl, ?_⟩
    cases q with | mk arp addrs4 dups nd => cases nd; dsimp only at hup; subst hup; rfl
  | cons u rest ih =>
    intro q hup
    let q1 : _root_.Link.Calls.State := { q with nd := { q.nd with owedUp := rest } }
    have hstep : _root_.Link.Calls.Step c q (.up u none) q1 :=
      ⟨[], rest, by simpa using hup, by simp [bare, q1]⟩
    obtain ⟨q', hrun', hq'⟩ := ih q1 rfl
    refine ⟨q', ?_, by rw [hq']⟩
    simpa using LinkLayerState.runs_append (LinkLayerProgress.runs_single_step hstep) hrun'

/-- Link's own events finish any state on the IP medium, from any time. -/
theorem bareConfig_finishes {c₀ : _root_.Link.Calls.Config} {s : lm.State} {cs : LinkConfigState}
    (inv : BareIpInv (ahead := ahead) (effectiveConfig c₀ cs) s cs.state) (t : Nat) : Finishes c₀ cs t := by
  obtain ⟨q', hrun', hq'⟩ := bareConfig_drain_owedUp inv.bareIp_true cs.state.nd.owedUp cs.state rfl
  refine ⟨_, q', ?_, ?_, hrun', ?_⟩
  · intro e he
    obtain ⟨u, -, rfl⟩ := List.mem_map.mp he
    exact ⟨rfl, rfl⟩
  · intro e he t' ht'
    obtain ⟨u, -, rfl⟩ := List.mem_map.mp he
    cases ht'
  · have inv' : BareIpInv (ahead := ahead) (effectiveConfig c₀ cs) { s with owed_up_len := 0#usize } q' :=
      (LinkBareIpFrame.inv_frame inv [.owedUpLen] [.ndOwedUp]
        (by frame_same)
        (by frame_same [hq'])
        (by
          bare_frame_rest
          case owedUpLenLe => change (0#usize).val ≤ s.upward_notices.val; exact Nat.zero_le _
          case owedUpEq => rw [hq']; simp [ringElems]))
    exact (bare_done_iff inv').mpr (by rw [hq'])

theorem bareConfig_onTime {c₀ : _root_.Link.Calls.Config}
    {s' : lm.State} {l es : List LinkConfigEv} {cs' : LinkConfigState}
    (hrun' : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) (l ++ es) cs')
    (inv' : BareIpInv (ahead := ahead) (effectiveConfig c₀ cs') s' cs'.state) (t1 t2 : Nat) :
    Machines.Calls.OnTime (linkConfigRfc c₀) l es t1 t2 :=
  fun _ => (bareConfig_finishes inv' t1).recoverable hrun'

/-- No event of such a link leaves anything late, at any time: it owes nothing with a deadline. -/
theorem BareIpLogRel.onTime {c₀ : _root_.Link.Calls.Config} {s : lm.State}
    {l es : List LinkConfigEv} {h : LinkCrossed} (rel : BareIpLogRel ahead c₀ s (l ++ es) h) (t t' : Nat) :
    Machines.Calls.OnTime (linkConfigRfc c₀) l es t t' := by
  obtain ⟨_, body⟩ := rel
  exact bareConfig_onTime body.runs body.inv t t'

/-- Extend `BareIpConfigRelBody` along a normal `_root_.Link.Calls.Step` run at the
current effective configuration. -/
theorem BareIpConfigRelBody.extend_normal {c₀ : _root_.Link.Calls.Config}
    {s s' : lm.State} {l : List LinkConfigEv} {es : List _root_.Link.Calls.Ev}
    {h xs : LinkCrossed} {cs : LinkConfigState} {q' : _root_.Link.Calls.State}
    (body : BareIpConfigRelBody (ahead := ahead) c₀ s l h cs)
    (hstep : Machines.Rfc.Runs (fun x => x = cs.state)
      (_root_.Link.Calls.Step (effectiveConfig c₀ cs)) es q')
    (inv' : BareIpInv (ahead := ahead) (effectiveConfig c₀ cs) s' q')
    (used' : s'.neighbours_used.val ≤ s'.neighbours.val.length)
    (hb : es.flatMap (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).below =
      Machines.Calls.tookBelow _root_.Link.Calls.linkReading h xs)
    (ha : es.flatMap (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).above =
      Machines.Calls.tookAbove _root_.Link.Calls.linkReading h xs)
    (hu : List.Forall₂ _root_.Link.Calls.linkReading.up (Machines.Calls.ups xs)
      (es.flatMap (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).up))
    (hd : List.Forall₂ _root_.Link.Calls.linkReading.down (Machines.Calls.downs xs)
      (es.flatMap (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).down)) :
    BareIpConfigRelBody (ahead := ahead) c₀ s' (l ++ es.map LinkConfigEv.normal) (h ++ xs) { cs with state := q' } := by
  have hb' : (es.map LinkConfigEv.normal).flatMap (linkConfigRfc c₀).below =
      Machines.Calls.tookBelow _root_.Link.Calls.linkReading h xs := by
    simpa [linkConfigRfc, Machines.Rfc.ofSteps, _root_.Link.Calls.rfc, List.flatMap_map] using hb
  have ha' : (es.map LinkConfigEv.normal).flatMap (linkConfigRfc c₀).above =
      Machines.Calls.tookAbove _root_.Link.Calls.linkReading h xs := by
    simpa [linkConfigRfc, Machines.Rfc.ofSteps, _root_.Link.Calls.rfc, List.flatMap_map] using ha
  have hu' : List.Forall₂ _root_.Link.Calls.linkReading.up (Machines.Calls.ups xs)
      ((es.map LinkConfigEv.normal).flatMap (linkConfigRfc c₀).up) := by
    simpa [linkConfigRfc, Machines.Rfc.ofSteps, _root_.Link.Calls.rfc, List.flatMap_map] using hu
  have hd' : List.Forall₂ _root_.Link.Calls.linkReading.down (Machines.Calls.downs xs)
      ((es.map LinkConfigEv.normal).flatMap (linkConfigRfc c₀).down) := by
    simpa [linkConfigRfc, Machines.Rfc.ofSteps, _root_.Link.Calls.rfc, List.flatMap_map] using hd
  refine
    { runs := linkConfigRuns_append_normal body.runs hstep
      kept :=
        { allowed := ⟨{ cs with state := q' }, linkConfigRuns_append_normal body.runs hstep⟩
          below := by rw [List.flatMap_append, Machines.Calls.tookBelow_append, List.nil_append, body.kept.below, hb']
          above := by rw [List.flatMap_append, Machines.Calls.tookAbove_append, List.nil_append, body.kept.above, ha']
          up := by
            simp only [Machines.Calls.ups, Machines.Rfc.madeUp, List.filterMap_append, List.flatMap_append]
            exact bareConfig_forall₂_append body.kept.up hu'
          down := by
            simp only [Machines.Calls.downs, Machines.Rfc.madeDown, List.filterMap_append, List.flatMap_append]
            exact bareConfig_forall₂_append body.kept.down hd' }
      inv := inv'
      used_le := used' }

/-! ## Ignored clock parameter and literal, unguarded `LinkRoutesStep` -/

private theorem linkConfigKept_append_silent_bare {c₀ : _root_.Link.Calls.Config}
    {l : List LinkConfigEv} {h : LinkCrossed} {cs cs' : LinkConfigState} {ev : LinkConfigEv}
    (hrun : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs)
    (hkept : Machines.Calls.Kept (linkConfigRfc c₀) _root_.Link.Calls.linkReading l h)
    (hstep : LinkConfigStep c₀ cs ev cs')
    (hb : (linkConfigRfc c₀).below ev = []) (ha : (linkConfigRfc c₀).above ev = [])
    (hu : (linkConfigRfc c₀).up ev = []) (hd : (linkConfigRfc c₀).down ev = []) :
    Machines.Calls.Kept (linkConfigRfc c₀) _root_.Link.Calls.linkReading (l ++ [ev]) h :=
  { allowed := ⟨cs', .snoc hrun hstep⟩
    below := by simp [List.flatMap_append, hb, hkept.below]
    above := by simp [List.flatMap_append, ha, hkept.above]
    up := by simpa [Machines.Rfc.madeUp, List.flatMap_append, hu] using hkept.up
    down := by simpa [Machines.Rfc.madeDown, List.flatMap_append, hd] using hkept.down }

theorem BareIpLogRel.address4_step {c₀ : _root_.Link.Calls.Config}
    {s : lm.State} {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : BareIpLogRel ahead c₀ s l h) (rq : fictionet_interface_packets.Address4Request) :
    ∃ s', Link.address4 lm.mem s rq = ok s' ∧
      BareIpLogRel ahead c₀ s' (l ++ [.directAddress4 (readAddress4Request rq)]) h ∧
      s'.now = s.now := by
  obtain ⟨cs, body⟩ := rel
  obtain ⟨s', q', hrun, hstep, hinv', hnb', hnow⟩ := bareIp_address4_spec_unused body.inv rq
  let cs' : LinkConfigState := { cs with state := q' }
  have hstep' : LinkConfigStep c₀ cs (.directAddress4 (readAddress4Request rq)) cs' := ⟨hstep, rfl, rfl⟩
  exact ⟨s', hrun, ⟨cs',
    { runs := .snoc body.runs hstep'
      kept := linkConfigKept_append_silent_bare body.runs body.kept hstep' rfl rfl rfl rfl
      inv := hinv'
      used_le := by rw [hnb', (tablePlaces_eq.mp (address4_step_kept hrun).places).1]; exact body.used_le }⟩, hnow⟩

theorem BareIpLogRel.set_ipv4_broadcasts_step {c₀ : _root_.Link.Calls.Config}
    {s : lm.State} {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : BareIpLogRel ahead c₀ s l h) (bs : Slice U32) :
    ∃ s', Link.set_ipv4_broadcasts lm.mem s bs = ok s' ∧
      BareIpLogRel ahead c₀ s'
        (l ++ [.directSetIpv4Broadcasts ((bs.val.take (min s.broadcasts_capacity.val 4)).map bytes4)]) h ∧
      s'.now = s.now := by
  obtain ⟨cs, body⟩ := rel
  let newBs := (bs.val.take (min s.broadcasts_capacity.val 4)).map bytes4
  obtain ⟨s', hrun, hinv', hused', hnow⟩ := bareIp_set_ipv4_broadcasts_spec body.inv body.used_le bs
  let cs' : LinkConfigState :=
    { cs with broadcasts := newBs, state := filterBroadcastArp (withBroadcasts c₀ newBs) cs.state }
  have hstep' : LinkConfigStep c₀ cs (.directSetIpv4Broadcasts newBs) cs' := rfl
  have hCfgEq : withBroadcasts (effectiveConfig c₀ cs) newBs = effectiveConfig c₀ cs' := rfl
  exact ⟨s', hrun, ⟨cs',
    { runs := .snoc body.runs hstep'
      kept := linkConfigKept_append_silent_bare body.runs body.kept hstep' rfl rfl rfl rfl
      inv := by rwa [← hCfgEq]
      used_le := hused' }⟩, hnow⟩

theorem BareIpLogRel.request6_step {c₀ : _root_.Link.Calls.Config}
    {s : lm.State} {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : BareIpLogRel ahead c₀ s l h) (now : U64)
    (rq : fictionet_interface_packets.AddressRequest) :
    ∃ s' own' reports, discovery.Link.request lm.mem s now rq = ok s' ∧
      BareIpLogRel ahead c₀ s'
        (l ++ [.directRequest6 ((linkConfigRfc c₀).latest l) (readAddressRequest rq) own' reports]) h ∧
      s'.now = s.now := by
  obtain ⟨cs, body⟩ := rel
  obtain ⟨s', own', reports, q', hrun, hstep, hinv', hnb', hnow⟩ := bareIp_request_spec_unused body.inv now rq
  rw [linkConfigRuns_clock_eq_latest body.runs] at hstep
  let cs' : LinkConfigState := { cs with state := q' }
  have hstep' : LinkConfigStep c₀ cs
      (.directRequest6 ((linkConfigRfc c₀).latest l) (readAddressRequest rq) own' reports) cs' := ⟨hstep, rfl, rfl⟩
  exact ⟨s', own', reports, hrun, ⟨cs',
    { runs := .snoc body.runs hstep'
      kept := linkConfigKept_append_silent_bare body.runs body.kept hstep' rfl rfl rfl rfl
      inv := hinv'
      used_le := by rw [hnb', (tablePlaces_eq.mp (request_step_kept hrun).places).1]; exact body.used_le }⟩, hnow⟩

theorem BareIpConfigRel.of_bareIpRel {c₀ : _root_.Link.Calls.Config}
    {s : lm.State} {l : List _root_.Link.Calls.Ev} {h : LinkCrossed}
    (rel : BareIpRel c₀ s l h) (used_le : s.neighbours_used.val ≤ s.neighbours.val.length) :
    BareIpConfigRel c₀ s (l.map LinkConfigEv.normal) h :=
  BareIpLogRel.of_bareIpRel rel used_le
theorem BareIpConfigRel.medium_eq {c₀ : _root_.Link.Calls.Config}
    {s : lm.State} {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : BareIpConfigRel c₀ s l h) : s.medium = .Ip :=
  BareIpLogRel.medium_eq rel
theorem BareIpConfigRel.neighbours_used_le {c₀ : _root_.Link.Calls.Config}
    {s : lm.State} {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : BareIpConfigRel c₀ s l h) : s.neighbours_used.val ≤ s.neighbours.val.length :=
  BareIpLogRel.neighbours_used_le rel
theorem BareIpConfigRel.outgoing_mtus {c₀ : _root_.Link.Calls.Config}
    {s : lm.State} {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : BareIpConfigRel c₀ s l h) :
    s.medium = .Ip ∧
    s.device_mtu.val = c₀.deviceMtu ∧
    s.device_mtu.val = c₀.station.deviceMtu ∧
    s.nd.link_mtu = s.device_mtu ∧
    (∀ hop, LinkEffect.sendMtu s hop = s.device_mtu) ∧
    s.device_mtu.val ≤ 65535 :=
  BareIpLogRel.outgoing_mtus rel
theorem BareIpConfigRel.mtu_eq_start {c₀ : _root_.Link.Calls.Config}
    {s₀ s : lm.State} {l : List LinkConfigEv} {h : LinkCrossed}
    (start : BareIpConfigRel c₀ s₀ [] []) (live : BareIpConfigRel c₀ s l h) :
    s.device_mtu = s₀.device_mtu ∧ s.nd.link_mtu = s₀.device_mtu :=
  BareIpLogRel.mtu_eq_start start live
theorem BareIpConfigRel.now_eq_latest {c₀ : _root_.Link.Calls.Config}
    {s : lm.State} {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : BareIpConfigRel c₀ s l h) :
    s.now.val = (linkConfigRfc c₀).latest l :=
  BareIpLogRel.now_eq_latest rel
theorem BareIpConfigRel.onTime {c₀ : _root_.Link.Calls.Config} {s : lm.State}
    {l es : List LinkConfigEv} {h : LinkCrossed} (rel : BareIpConfigRel c₀ s (l ++ es) h) (t t' : Nat) :
    Machines.Calls.OnTime (linkConfigRfc c₀) l es t t' :=
  BareIpLogRel.onTime rel t t'
theorem BareIpConfigRel.address4_step {c₀ : _root_.Link.Calls.Config}
    {s : lm.State} {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : BareIpConfigRel c₀ s l h) (rq : fictionet_interface_packets.Address4Request) :
    ∃ s', Link.address4 lm.mem s rq = ok s' ∧
      BareIpConfigRel c₀ s' (l ++ [.directAddress4 (readAddress4Request rq)]) h ∧
      s'.now = s.now :=
  BareIpLogRel.address4_step rel rq
theorem BareIpConfigRel.set_ipv4_broadcasts_step {c₀ : _root_.Link.Calls.Config}
    {s : lm.State} {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : BareIpConfigRel c₀ s l h) (bs : Slice U32) :
    ∃ s', Link.set_ipv4_broadcasts lm.mem s bs = ok s' ∧
      BareIpConfigRel c₀ s'
        (l ++ [.directSetIpv4Broadcasts ((bs.val.take (min s.broadcasts_capacity.val 4)).map bytes4)]) h ∧
      s'.now = s.now :=
  BareIpLogRel.set_ipv4_broadcasts_step rel bs

theorem BareIpConfigRel.request6_step {c₀ : _root_.Link.Calls.Config}
    {s : lm.State} {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : BareIpConfigRel c₀ s l h) (now : U64)
    (rq : fictionet_interface_packets.AddressRequest) :
    ∃ s' own' reports, discovery.Link.request lm.mem s now rq = ok s' ∧
      BareIpConfigRel c₀ s' (l ++ [.directRequest6 s.now.val (readAddressRequest rq) own' reports]) h ∧
      s'.now = s.now := by
  simpa only [← rel.now_eq_latest] using (BareIpLogRel.request6_step rel now rq)

end LinkLayerForm
