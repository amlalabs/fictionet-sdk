import LinkLayer.Lemmas.Nd.Bridge.Ops.Request
import LinkLayer.Top.Deps.CallStart
import LinkLayer.Top.Deps.SolicitAtInv
import LinkLayer.Top.Form.BroadcastInv
import LinkLayer.Top.Form.Normal
import LinkLayer.Top.Form.Runs
import LinkLayer.Top.Form.Setters.Broadcasts
import LinkLayer.Top.Form.PlainLog

/-! # The relation of an Ethernet link with IPv6 and its log

`LinkConfigRel c₀` ties an Ethernet link of MTU 1280 or more to a log of `linkConfigRfc c₀`. The setters
at the link's own clock keep it; `Ethernet/Clock.lean` has a later clock. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_link
open LinkLayerState LinkLayerTop LinkLayerArp LinkLayerNdCore LinkLayerNdBridge LinkDriven LinkEffect

set_option autoImplicit false

namespace LinkLayerForm

variable {lm : _root_.Link.Calls.LinkMemory}

/-- Witnessed body of `LinkConfigRel` for an IPv6-capable Ethernet link at
evolving RFC state `cs`. -/
structure LinkConfigRelBody (c₀ : _root_.Link.Calls.Config)
    (s : lm.State) (l : List LinkConfigEv) (h : LinkCrossed)
    (cs : LinkConfigState) : Prop where
  runs : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs
  kept : Machines.Calls.Kept (linkConfigRfc c₀) linkReading l h
  plain : PlainLog l
  inv : StateInv (effectiveConfig c₀ cs) s cs.state
  solicit_at : SolicitAtInv s
  cap_fresh : ResolutionCapacity s ∧
    ∀ ea ∈ cs.state.arp.table, cs.state.arp.clock < ea.2.merged + (effectiveConfig c₀ cs).station.timeout
  quiet : Quiet (effectiveConfig c₀ cs) s cs.state
  ns_late : NsLate s cs.state
  quiet_next : QuietNext (effectiveConfig c₀ cs) s cs.state

/-- Evolving Link relation over `linkConfigRfc c₀`, lifting `LinkLayerTop.TopRel`. -/
def LinkConfigRel (c₀ : _root_.Link.Calls.Config)
    (s : lm.State) (l : List LinkConfigEv) (h : LinkCrossed) : Prop :=
  ∃ cs : LinkConfigState, LinkConfigRelBody c₀ s l h cs

/-- Pending Link-to-IP reports in `s.owed_up` agree verbatim (in FIFO order)
with `cs.state.nd.owedUp`. -/
theorem LinkConfigRel.pending_reports_eq {c₀ : _root_.Link.Calls.Config}
    {s : lm.State} {l : List LinkConfigEv} {h : LinkCrossed} {cs : LinkConfigState}
    (body : LinkConfigRelBody c₀ s l h cs) :
    cs.state.nd.owedUp = (linkPendingReports s).map readOwedUp :=
  body.inv.owed_up_eq

/-- Zero-loss lift of any reachable static `LinkLayerTop.TopRel c₀` state into
`LinkConfigRel c₀`. -/
theorem LinkConfigRel.of_topRel {c₀ : _root_.Link.Calls.Config}
    {s : lm.State} {l : List _root_.Link.Calls.Ev} {h : LinkCrossed}
    (rel : TopRel c₀ s l h) (plain : PlainLog (l.map .normal)) :
    LinkConfigRel c₀ s (l.map LinkConfigEv.normal) h := by
  obtain ⟨q, hrun, hkept, hinv, hsol, hcf, hq, hl, hqn⟩ := rel
  have heff : effectiveConfig c₀ ⟨c₀.station.ipv4Broadcasts, .ofConfig c₀, q⟩ = c₀ := effectiveConfig_start c₀ q
  exact ⟨⟨c₀.station.ipv4Broadcasts, .ofConfig c₀, q⟩,
    { runs := linkConfigRuns_of_normal hrun
      kept := linkConfigKept_of_normal hkept
      plain
      inv := by rwa [heff]
      solicit_at := hsol
      cap_fresh := by rwa [heff]
      quiet := by rwa [heff]
      ns_late := hl
      quiet_next := by rwa [heff] }⟩

private theorem linkConfigKept_append_silent {c₀ : _root_.Link.Calls.Config}
    {l : List LinkConfigEv} {h : LinkCrossed} {cs cs' : LinkConfigState} {ev : LinkConfigEv}
    (hrun : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs)
    (hkept : Machines.Calls.Kept (linkConfigRfc c₀) linkReading l h)
    (hstep : LinkConfigStep c₀ cs ev cs')
    (hb : (linkConfigRfc c₀).below ev = []) (ha : (linkConfigRfc c₀).above ev = [])
    (hu : (linkConfigRfc c₀).up ev = []) (hd : (linkConfigRfc c₀).down ev = []) :
    Machines.Calls.Kept (linkConfigRfc c₀) linkReading (l ++ [ev]) h :=
  { allowed := ⟨cs', .snoc hrun hstep⟩
    below := by simp [List.flatMap_append, hb, hkept.below]
    above := by simp [List.flatMap_append, ha, hkept.above]
    up := by simpa [Machines.Rfc.madeUp, List.flatMap_append, hu] using hkept.up
    down := by simpa [Machines.Rfc.madeDown, List.flatMap_append, hd] using hkept.down }

/-- Direct `Link.address4` under `LinkConfigRel`, made while the Link's own clock stands at `clock`:
a poll with nothing due leaves it behind. The Link-to-IP history `h` is unchanged. -/
theorem LinkConfigRel.address4_step_at {c₀ : _root_.Link.Calls.Config}
    {s : lm.State} {l : List LinkConfigEv} {h : LinkCrossed} {clock : U64}
    (rel : LinkConfigRel c₀ s l h)
    (rq : fictionet_interface_packets.Address4Request) :
    ∃ s', Link.address4 lm.mem { s with now := clock } rq = ok s' ∧
      LinkConfigRel c₀ { s' with now := s.now } (l ++ [.directAddress4 (readAddress4Request rq)]) h := by
  obtain ⟨cs, body⟩ := rel
  obtain ⟨s0, q', hrun, hstep, hinv', hframe⟩ := address4_spec_at body.inv rq
  let s' : lm.State := { s0 with now := s.now }
  obtain ⟨hNd, hTable, hClock⟩ := address4_step_keeps hstep
  let cs' : LinkConfigState := { cs with state := q' }
  have heff : effectiveConfig c₀ cs' = effectiveConfig c₀ cs := rfl
  have hstep' : LinkConfigStep c₀ cs (.directAddress4 (readAddress4Request rq)) cs' := ⟨hstep, rfl, rfl⟩
  have hNdEq : s'.nd = s.nd := congrArg (·.nd) hframe
  have hNowEq : s'.now = s.now := congrArg (·.now) hframe
  have hOwedUpLenEq : s'.owed_up_len = s.owed_up_len := congrArg (·.owed_up_len) hframe
  have hNbEq : s'.neighbours = s.neighbours := congrArg (·.neighbours) hframe
  refine ⟨s0, hrun, cs',
    { runs := .snoc body.runs hstep'
      kept := linkConfigKept_append_silent body.runs body.kept hstep' rfl rfl rfl rfl
      plain := body.plain.direct
      inv := hinv'
      solicit_at := solicitAtInv_of_rsFields (congrArg rsFields hNdEq) body.solicit_at
      cap_fresh := ⟨by
        have hcap := body.cap_fresh.1
        unfold ResolutionCapacity pendingArpCount pendingNdCount at hcap ⊢
        rwa [hOwedUpLenEq, hNbEq, hNdEq, show s'.owed_up = s.owed_up from congrArg (·.owed_up) hframe], by
        simpa [cs', heff, hTable, hClock] using body.cap_fresh.2⟩
      quiet := by
        intro hsome hnm
        have := body.quiet (by simpa [cs', hNowEq, hNd] using hsome) (by simpa [cs', hNd] using hnm)
        simpa [cs', heff, hNowEq, hNd] using this
      ns_late := by
        intro hdef waits p hp
        have := body.ns_late (by simpa [cs', hNowEq, hNd] using hdef)
          (by simpa [cs', hNd] using waits) p (by simpa [cs', hNd] using hp)
        simpa [cs', hNowEq, hNd] using this
      quiet_next := by
        intro hsome
        have := body.quiet_next (by simpa [cs', hNowEq, hNd] using hsome)
        simpa [cs', heff, hNowEq, hNd] using this }⟩

/-- The same at the Link's own clock. -/
theorem LinkConfigRel.address4_step {c₀ : _root_.Link.Calls.Config}
    {s : lm.State} {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : LinkConfigRel c₀ s l h) (rq : fictionet_interface_packets.Address4Request) :
    ∃ s', Link.address4 lm.mem s rq = ok s' ∧
      LinkConfigRel c₀ s' (l ++ [.directAddress4 (readAddress4Request rq)]) h := by
  obtain ⟨s', hrun, after⟩ := rel.address4_step_at (clock := s.now) rq
  have hrun : Link.address4 lm.mem s rq = ok s' := hrun
  have whole : ({ s' with now := s.now } : lm.State) = s' := by rw [← (LinkEffect.address4_keeps_parts lm.mem hrun).now]
  exact ⟨s', hrun, whole ▸ after⟩

/-- Direct `Link.set_ipv4_broadcasts` under `LinkConfigRel` (any ARP table), made
while the Link's own clock may still be at an earlier `clock`: a poll with nothing due
leaves it there. The step sets the station's broadcasts
and leaves the Link-to-IP history `h`. -/
theorem LinkConfigRel.set_ipv4_broadcasts_step_at {c₀ : _root_.Link.Calls.Config}
    {s : lm.State} {l : List LinkConfigEv} {h : LinkCrossed} {clock : U64}
    (rel : LinkConfigRel c₀ s l h) (early : clock.val ≤ s.now.val) (bs : Slice U32) :
    ∃ s', Link.set_ipv4_broadcasts lm.mem { s with now := clock } bs = ok s' ∧
      LinkConfigRel c₀ { s' with now := s.now }
        (l ++ [.directSetIpv4Broadcasts ((bs.val.take (min s.broadcasts_capacity.val 4)).map bytes4)]) h := by
  obtain ⟨cs, body⟩ := rel
  obtain ⟨s0, hrun⟩ := LinkLayerTop.set_ipv4_broadcasts_returns { s with now := clock } bs body.inv.nb_used_bound.1
  let newBs := (bs.val.take (min s.broadcasts_capacity.val 4)).map bytes4
  obtain ⟨hKeeps, _, _⟩ := link_set_ipv4_broadcasts_keeps_parts hrun
  obtain ⟨hInv', hCap'⟩ := stateInv_set_ipv4_broadcasts_at body.inv early hrun
  refine ⟨s0, hrun, ?_⟩
  let s' : lm.State := { s0 with now := s.now }
  have hnow : s'.now = s.now := rfl
  let cs' : LinkConfigState :=
    { cs with broadcasts := newBs, state := filterBroadcastArp (withBroadcasts c₀ newBs) cs.state }
  have hInv'' : StateInv (effectiveConfig c₀ cs') s' cs'.state := by
    exact hInv'
  have hstep' : LinkConfigStep c₀ cs (.directSetIpv4Broadcasts newBs) cs' := rfl
  have hSol' : SolicitAtInv s' := by
    have h1 : s'.nd.solicitations = s.nd.solicitations := hKeeps .ndSolicitations (by decide)
    have h2 : s'.nd.solicit_at = s.nd.solicit_at := hKeeps .ndSolicitAt (by decide)
    have h3 : s'.nd.enabled_at = s.nd.enabled_at := hKeeps .ndEnabledAt (by decide)
    have h4 : s'.nd.rs_delay = s.nd.rs_delay := hKeeps .ndRsDelay (by decide)
    have h5 : s'.nd.last_rs = s.nd.last_rs := hKeeps .ndLastRs (by decide)
    exact solicitAtInv_of_rsFields (by simp [rsFields, h1, h2, h3, h4, h5]) body.solicit_at
  have hOverdueEq : ∀ t, cs'.state.nd.Overdue (effectiveConfig c₀ cs') t ↔
      cs.state.nd.Overdue (effectiveConfig c₀ cs) t := fun _ => Iff.rfl
  refine ⟨cs',
    { runs := .snoc body.runs hstep'
      kept := linkConfigKept_append_silent body.runs body.kept hstep' rfl rfl rfl rfl
      plain := body.plain.direct
      inv := hInv''
      solicit_at := hSol'
      cap_fresh := ⟨hCap' body.cap_fresh.1, by
        simpa [cs', effectiveConfig, filterBroadcastArp, withBroadcasts] using body.cap_fresh.2⟩
      quiet := fun hsome hnm => by
        rw [hnow, hOverdueEq]
        exact body.quiet (by simpa [cs', hnow, filterBroadcastArp] using hsome) hnm
      ns_late := fun hdef waits p hp => by
        rw [hnow]
        exact body.ns_late (by simpa [cs', hnow, filterBroadcastArp] using hdef) waits p hp
      quiet_next := fun hsome => by
        rw [hnow, hOverdueEq]
        exact body.quiet_next (by simpa [cs', hnow, filterBroadcastArp] using hsome) }⟩

/-- The same at the Link's own clock. -/
theorem LinkConfigRel.set_ipv4_broadcasts_step {c₀ : _root_.Link.Calls.Config}
    {s : lm.State} {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : LinkConfigRel c₀ s l h) (bs : Slice U32) :
    ∃ s', Link.set_ipv4_broadcasts lm.mem s bs = ok s' ∧
      LinkConfigRel c₀ s'
        (l ++ [.directSetIpv4Broadcasts ((bs.val.take (min s.broadcasts_capacity.val 4)).map bytes4)]) h := by
  obtain ⟨s', hrun, after⟩ := rel.set_ipv4_broadcasts_step_at (clock := s.now) (Nat.le_refl _) bs
  have hrun : Link.set_ipv4_broadcasts lm.mem s bs = ok s' := hrun
  have whole : ({ s' with now := s.now } : lm.State) = s' := by
    rw [← (link_set_ipv4_broadcasts_keeps_parts hrun).2.1]
  exact ⟨s', hrun, whole ▸ after⟩

/-- Unconditional unchanged-clock direct `discovery.Link.request` step at `s.now`
under `LinkConfigRel`, preceded by `startEvents` putting off any waiting
solicitations at `s.now`, preserving FIFO report order and leaving Link-to-IP
history `h` unchanged. -/
theorem LinkConfigRel.request6_step {c₀ : _root_.Link.Calls.Config}
    {s : lm.State} {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : LinkConfigRel c₀ s l h) (rq : fictionet_interface_packets.AddressRequest) :
    ∃ s' own' reports cs, discovery.Link.request lm.mem s s.now rq = ok s' ∧
      LinkConfigRelBody c₀ s l h cs ∧
      LinkConfigRel c₀ s'
        (l ++ (LinkLayerProgress.startEvents cs.state.nd s.now.val).map LinkConfigEv.normal ++
          [.directRequest6 s.now.val (readAddressRequest rq) own' reports]) h := by
  obtain ⟨cs, body⟩ := rel
  let c := effectiveConfig c₀ cs
  let es1 := LinkLayerProgress.startEvents cs.state.nd s.now.val
  obtain ⟨missed, seen⟩ := _root_.Link.Calls.exists_missedAt c cs.state.nd s.now.val
  have held : LinkLayerProgress.waiting cs.state.nd ⊆ cs.state.nd.owedNs := by
    unfold LinkLayerProgress.waiting
    split <;> simp
  let q1 := LinkLayerProgress.started cs.state s.now.val missed
  have hrun1 : Machines.Rfc.Runs (fun x => x = cs.state) (_root_.Link.Calls.Step c) es1 q1 :=
    LinkLayerProgress.runs_started (le_of_eq body.inv.clock_eq) body.inv.ipv6_enabled seen
  have hinv1 : StateInv c s q1 := by
    have moved := (LinkLayerNdRecv.putOff_keeps_inv (body.inv.tick s.now (le_refl _)) held).with_missedDeadline missed
      fun old => seen.mpr (.inl old)
    have s_eq : ({ s with now := s.now } : lm.State) = s := by cases s; rfl
    exact s_eq ▸ moved
  have hsil1 : ∀ e ∈ es1, LinkSilentStamped c s.now.val e := fun e member => by
    rcases LinkLayerProgress.mem_startEvents member with rfl | ⟨a, act, rfl⟩ <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hclean1 : LinkLayerTop.SettledAt c s cs.state s.now.val → LinkLayerTop.CleanAt c s q1 s.now.val := fun settled => by
    have unmissed : missed = false := Bool.eq_false_iff.mpr fun marked =>
      (seen.mp marked).elim (fun old => by simp [settled.1] at old) settled.2.1
    exact cleanAt_of_not_overdue hinv1 (le_refl _) unmissed
      (LinkLayerProgress.not_late_started settled.2.1)
  obtain ⟨s', own', reports, q', post⟩ := request_spec_with_capacity hinv1 rq
  have hrun := post.run
  have hstep := post.step
  have hinv' := post.inv
  have hcap' := post.capacity body.cap_fresh.1
  have hsol' : SolicitAtInv s' := request_preserves_solicitAtInv hrun body.solicit_at
  have hclk : q'.arp.clock = s.now.val := by
    rcases hstep with ⟨_, _, _, ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩⟩ <;> rfl
  have hnow' : s'.now.val = s.now.val := by rw [← hinv'.clock_eq, hclk]
  have hrun_es : Machines.Rfc.Runs (fun x => x = cs.state) (_root_.Link.Calls.Step c)
      (es1 ++ [.request s.now.val (readAddressRequest rq) own' reports]) q' :=
    runs_append hrun1 (runs_single hstep)
  have hnodef : ∀ e ∈ es1 ++ [_root_.Link.Calls.Ev.request s.now.val (readAddressRequest rq) own' reports],
      ∀ t, e ≠ .deferred t := fun e he t => by
    rcases List.mem_append.mp he with h1 | h2
    · rcases LinkLayerProgress.mem_startEvents h1 with rfl | ⟨_, _, rfl⟩ <;> exact fun hc => by cases hc
    · simp at h2; subst h2; intro hc; cases hc
  have hputs : LinkLayerProgress.PutsOff s.now.val cs.state.nd
      (es1 ++ [_root_.Link.Calls.Ev.request s.now.val (readAddressRequest rq) own' reports]) :=
    LinkLayerProgress.putsOff_startEvents.append _
  have hclean : LinkLayerTop.SettledAt c s cs.state s'.now.val →
      LinkLayerTop.SettledAt c s' q' s'.now.val := by
    intro hcl
    rw [hnow'] at hcl ⊢
    have hcl1 := hclean1 hcl
    have hown_valid : ∀ o ∈ q1.nd.own,
        _root_.Link.Nd.isUnspecified o.address = false ∧
        _root_.Link.Nd.isLoopback o.address = false ∧
        _root_.Link.Nd.isMulticast o.address = false := by
      intro o ho
      have hwf := LinkLayerNdWire.sender_wellFormed hinv1
      have hmem : (q1.nd.sender c).assigned o.address ∨
          (q1.nd.sender c).dadInProgress o.address := by
        unfold _root_.Link.Calls.NdState.sender _root_.Link.Calls.NdState.assigned
        cases hst : o.status with
        | assigned _ => left; exact List.any_eq_true.mpr ⟨o, ho, by simp [hst]⟩
        | tentative d =>
          right; dsimp only; unfold _root_.Link.Calls.NdState.tentative _root_.Link.Calls.NdState.test
          rw [Option.isSome_iff_exists]
          cases hf : q1.nd.own.findSome? _ with
          | some d' => exact ⟨d', rfl⟩
          | none => have := List.findSome?_eq_none_iff.mp hf o ho; simp [hst] at this
      exact hwf.addresses_ok o.address (hmem.elim Or.inl (fun hm => Or.inr (Or.inr hm)))
    obtain ⟨hnm', hnod'⟩ := step_request_preserves_not_overdue hstep hcl1.1 hcl1.2.1 hown_valid
    exact (LinkLayerTop.cleanAt_of_not_overdue hinv' (le_of_eq hnow') hnm' hnod').settled
  have hquiet' : Quiet c s' q' :=
    Quiet.of_clean hrun_es body.inv body.quiet (le_of_eq hnow'.symm) hnodef hclean
  have hlate' : NsLate s' q' :=
    NsLate.of_runs hrun_es body.inv body.ns_late (le_of_eq hnow'.symm) hnodef hputs
  have hqnext' : QuietNext c s' q' := by
    intro hsome hod
    rw [LinkLayerProgress.runs_keeps_deferrals hrun_es hnodef] at hsome
    have heq := body.inv.deferral_at_now (le_of_eq hnow'.symm) hsome
    rw [heq] at hsome hod
    exact body.quiet_next hsome (LinkLayerProgress.runs_overdue_next_back hrun_es hnodef hputs
      (by rw [body.inv.timerSlack_eq]; decide) body.inv.clock_eq (by rw [hinv'.clock_eq, heq])
      hsome (linkConfigRuns_nsKind body.runs) (linkConfigRuns_ownNodup body.runs) hod)
  have hfresh' : ∀ ea ∈ q'.arp.table, q'.arp.clock < ea.2.merged + c.station.timeout := by
    have htbl : q'.arp.table = cs.state.arp.table := by
      rcases hstep with ⟨_, _, _, ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩⟩ <;> rfl
    rw [htbl, hclk, ← body.inv.clock_eq]
    exact body.cap_fresh.2
  let cs1 : LinkConfigState := { cs with state := q1 }
  let cs' : LinkConfigState := { cs with state := q' }
  have hruns1 : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀)
      (l ++ es1.map LinkConfigEv.normal) cs1 :=
    linkConfigRuns_append_normal body.runs hrun1
  have hkept1 : Machines.Calls.Kept (linkConfigRfc c₀) linkReading
      (l ++ es1.map LinkConfigEv.normal) h := by
    simpa using linkConfigKept_extend_normal body.runs hrun1 body.kept (xs := [])
      (List.flatMap_eq_nil_iff.mpr fun e he => (hsil1 e he).below_nil)
      (List.flatMap_eq_nil_iff.mpr fun e he => (hsil1 e he).above_nil)
      (by rw [List.flatMap_eq_nil_iff.mpr fun e he => (hsil1 e he).up_nil]; exact .nil)
      (by rw [List.flatMap_eq_nil_iff.mpr fun e he => (hsil1 e he).down_nil]; exact .nil)
  have hstep' : LinkConfigStep c₀ cs1 (.directRequest6 s.now.val (readAddressRequest rq) own' reports) cs' :=
    ⟨hstep, rfl, rfl⟩
  exact ⟨s', own', reports, cs, hrun, body, cs',
    { runs := .snoc hruns1 hstep'
      kept := linkConfigKept_append_silent hruns1 hkept1 hstep' rfl rfl rfl rfl
      plain := (body.plain.extend fun e member =>
        plainFrame_of_silent (hsil1 e member).below_nil (hsil1 e member).down_nil).direct
      inv := hinv'
      solicit_at := hsol'
      cap_fresh := ⟨hcap', hfresh'⟩
      quiet := hquiet'
      ns_late := hlate'
      quiet_next := hqnext' }⟩

/-- Generic normal-step extension of `LinkConfigRelBody` at the current evolved
`effectiveConfig c₀ cs`, appending `flush_expired_clean` so `cap_fresh` stays
fresh and discharging `Quiet`, `NsLate`, and `QuietNext` without needing a
static run from `State.initial`. -/
theorem LinkConfigRelBody.normal_extend {c₀ : _root_.Link.Calls.Config}
    {s s' : lm.State} {l : List LinkConfigEv} {es : List _root_.Link.Calls.Ev}
    {h xs : LinkCrossed} {cs : LinkConfigState} {q' : _root_.Link.Calls.State}
    (body : LinkConfigRelBody c₀ s l h cs)
    (hes : Machines.Rfc.Runs (fun x => x = cs.state)
      (_root_.Link.Calls.Step (effectiveConfig c₀ cs)) es q')
    (hb : es.flatMap (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).below =
      Machines.Calls.tookBelow linkReading h xs)
    (ha : es.flatMap (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).above =
      Machines.Calls.tookAbove linkReading h xs)
    (hu : List.Forall₂ linkReading.up (Machines.Calls.ups xs)
      (es.flatMap (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).up))
    (hd : List.Forall₂ linkReading.down (Machines.Calls.downs xs)
      (es.flatMap (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).down))
    (hinv' : StateInv (effectiveConfig c₀ cs) s' q') (hsol' : SolicitAtInv s')
    (hcap' : ResolutionCapacity s') (hnow : s.now.val ≤ s'.now.val)
    (hnodef : ∀ e ∈ es, ∀ t, e ≠ .deferred t)
    (hclean : LinkLayerTop.SettledAt (effectiveConfig c₀ cs) s cs.state s'.now.val →
      LinkLayerTop.SettledAt (effectiveConfig c₀ cs) s' q' s'.now.val)
    {t : Nat} (puts : LinkLayerProgress.PutsOff t cs.state.nd es)
    (plain : NoFrame xs ∨ ∀ e ∈ es, PlainFrame e := by exact .inl (by simp [NoFrame])) :
    ∃ (es_all : List _root_.Link.Calls.Ev) (qf : _root_.Link.Calls.State),
      LinkConfigRelBody c₀ s' (l ++ es_all.map LinkConfigEv.normal) (h ++ xs)
        { cs with state := qf } ∧
      (∀ e ∈ es, e ∈ es_all) ∧ ∀ e ∈ es_all, e ∈ es ∨ ∃ entry after, e = .station (.flush s'.now.val entry after) := by
  have hquiet' : Quiet (effectiveConfig c₀ cs) s' q' :=
    Quiet.of_clean hes body.inv body.quiet hnow hnodef hclean
  obtain ⟨esf, qf, flPost⟩ := flush_expired_clean hinv' hquiet'
  have hrun_all : Machines.Rfc.Runs (fun x => x = cs.state)
      (_root_.Link.Calls.Step (effectiveConfig c₀ cs)) (es ++ esf) qf :=
    runs_append hes flPost.runs
  have hnodef_all : ∀ e ∈ es ++ esf, ∀ t, e ≠ .deferred t := fun e he => by
    rcases List.mem_append.mp he with h1 | h2
    · exact hnodef e h1
    · exact LinkLayerProgress.no_deferred_of_below_nil (fun x hx => (flPost.silent x hx).below_nil) e h2
  have hkept_all : Machines.Calls.Kept (linkConfigRfc c₀) linkReading
      (l ++ (es ++ esf).map LinkConfigEv.normal) (h ++ xs) := by
    apply linkConfigKept_extend_normal body.runs hrun_all body.kept
    · rw [List.flatMap_append, hb, List.flatMap_eq_nil_iff.mpr (fun e he => (flPost.silent e he).below_nil), List.append_nil]
    · rw [List.flatMap_append, ha, List.flatMap_eq_nil_iff.mpr (fun e he => (flPost.silent e he).above_nil), List.append_nil]
    · rw [List.flatMap_append, List.flatMap_eq_nil_iff.mpr (fun e he => (flPost.silent e he).up_nil), List.append_nil]
      exact hu
    · rw [List.flatMap_append, List.flatMap_eq_nil_iff.mpr (fun e he => (flPost.silent e he).down_nil), List.append_nil]
      exact hd
  have hlateF : NsLate s' qf := NsLate.of_runs hrun_all body.inv body.ns_late hnow hnodef_all (puts.append esf)
  have hqnextF : QuietNext (effectiveConfig c₀ cs) s' qf := by
    intro hsome hod
    rw [LinkLayerProgress.runs_keeps_deferrals hrun_all hnodef_all] at hsome
    have heq := body.inv.deferral_at_now hnow hsome
    rw [heq] at hsome hod
    exact body.quiet_next hsome (LinkLayerProgress.runs_overdue_next_back hrun_all hnodef_all (puts.append esf)
      (by rw [body.inv.timerSlack_eq]; decide) body.inv.clock_eq (by rw [flPost.inv.clock_eq, heq])
      hsome (linkConfigRuns_nsKind body.runs) (linkConfigRuns_ownNodup body.runs) hod)
  exact ⟨es ++ esf, qf,
    { runs := linkConfigRuns_append_normal body.runs hrun_all
      kept := hkept_all
      plain := body.plain.extend fun e there => (List.mem_append.mp there).elim (plainFrame_of_crossed hb hd plain e)
        fun last => plainFrame_of_silent (flPost.silent e last).below_nil (flPost.silent e last).down_nil
      inv := flPost.inv
      solicit_at := hsol'
      cap_fresh := ⟨hcap', flPost.fresh⟩
      quiet := flPost.quiet
      ns_late := hlateF
      quiet_next := hqnextF },
    fun e he => List.mem_append_left _ he, fun e he => (List.mem_append.mp he).imp_right fun h2 => hinv'.clock_eq ▸ flPost.flushes e h2⟩

end LinkLayerForm
