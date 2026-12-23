import StackProofs.Top.Glue.PollEntryLinkConfigNative
import StackProofs.Top.Glue.PollEntryLinkConfigConflicts
import LinkLayer.Top.Form.BroadcastInv
import LinkLayer.Top.Form.Station
import LinkLayer.Top.Form.Rule
import LinkLayer.Top.Form.Normal
import LinkLayer.Top.Form.Runs
import LinkLayer.Top.Deps.Macros
import LinkLayer.Lemmas.Nd.Core.Sending6
import LinkLayer.Lemmas.Nd.Bridge.Ops.Request
import LinkLayer.Lemmas.Nd.Wire.Octets
import LinkLayer.Top.Deps.SilentAtRuns
import LinkLayer.Top.Deps.SolicitAtInv
import LinkLayer.Top.Deps.Quiet
import LinkLayer.Lemmas.Progress.OverdueNext

/-! # Evolving Link configuration relation and direct-step transitions (Lane 10a part 4)

Imports `LinkLayer.Top.Form.BroadcastInv` and (transitively re-exporting
the layer's form, `PollEntryLinkConfigConflicts`,
`PollEntryLinkConfigNative`, and `PollEntryLinkBroadcastNative`) and proves:
1. `LinkConfigRelBody` / `LinkConfigRel`: evolving Link relation over
   `linkConfigRfc` lifting `LinkLayerTop.TopRel` (`LinkConfigRel.of_topRel`)
   for IPv6-capable Ethernet links.
2. Unconditional unchanged-clock direct configuration transitions preserving
   Link-to-IP history `h` verbatim:
   - `LinkConfigRel.address4_step`
   - `LinkConfigRel.set_ipv4_broadcasts_step`
   - `LinkConfigRel.request6_step`
3. `LinkConfigRelBody.normal_extend`: generic normal-step extension at the
   current evolved `effectiveConfig c₀ cs`, enabling Lane 10b (`@inv-ranks`) to
   replay later reports through `linkTakes.pull` and `linkTakes.refused`.

Scope note: `LinkConfigRel` targets the full IPv6-capable Ethernet Link model
(`LinkLayerTop.TopRel` / `StateInv`), where all three direct configuration
operations (`address4`, live-cache `set_ipv4_broadcasts`, `request6` with DAD)
and `owed_up` reports interact. (`DisabledV6Eth` / `BareIp` keep private call
specs in `layers/link/`; `linkConfigRfc` itself is medium-independent.) -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_link
open LinkLayerState LinkLayerTop LinkLayerArp LinkLayerNdCore LinkLayerNdBridge LinkDriven LinkEffect

set_option autoImplicit false

open LinkLayerForm

namespace StackGlue.Poll

/-- Witnessed body of `LinkConfigRel` for an IPv6-capable Ethernet link at
evolving RFC state `cs`. -/
structure LinkConfigRelBody (c₀ : _root_.Link.Calls.Config)
    (s : StackDriven.LinkState) (l : List LinkConfigEv) (h : LinkCrossed)
    (cs : LinkConfigState) : Prop where
  runs : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs
  kept : Machines.Calls.Kept (linkConfigRfc c₀) linkReading l h
  inv : StateInv (effectiveConfig c₀ cs) s cs.state
  solicit_at : SolicitAtInv s
  cap_fresh : ResolutionCapacity s ∧
    ∀ ea ∈ cs.state.arp.table, cs.state.arp.clock < ea.2 + (effectiveConfig c₀ cs).station.timeout
  quiet : Quiet (effectiveConfig c₀ cs) s cs.state
  ns_late : NsLate s cs.state
  quiet_next : QuietNext (effectiveConfig c₀ cs) s cs.state

/-- Evolving Link relation over `linkConfigRfc c₀`, lifting `LinkLayerTop.TopRel`. -/
def LinkConfigRel (c₀ : _root_.Link.Calls.Config)
    (s : StackDriven.LinkState) (l : List LinkConfigEv) (h : LinkCrossed) : Prop :=
  ∃ cs : LinkConfigState, LinkConfigRelBody c₀ s l h cs

/-- Pending Link-to-IP reports in `s.owed_up` agree verbatim (in FIFO order)
with `cs.state.nd.owedUp`. -/
theorem LinkConfigRel.pending_reports_eq {c₀ : _root_.Link.Calls.Config}
    {s : StackDriven.LinkState} {l : List LinkConfigEv} {h : LinkCrossed} {cs : LinkConfigState}
    (body : LinkConfigRelBody c₀ s l h cs) :
    cs.state.nd.owedUp = (linkPendingReports s).map readOwedUp :=
  body.inv.owed_up_eq

/-- Zero-loss lift of any reachable static `LinkLayerTop.TopRel c₀` state into
`LinkConfigRel c₀`. -/
theorem LinkConfigRel.of_topRel {c₀ : _root_.Link.Calls.Config}
    {s : StackDriven.LinkState} {l : List _root_.Link.Calls.Ev} {h : LinkCrossed}
    (rel : TopRel c₀ s l h) :
    LinkConfigRel c₀ s (l.map LinkConfigEv.normal) h := by
  obtain ⟨q, hrun, hkept, hinv, hsol, hcf, hq, hl, hqn⟩ := rel
  have heff : effectiveConfig c₀ ⟨c₀.station.ipv4Broadcasts, .ofConfig c₀, q⟩ = c₀ := effectiveConfig_start c₀ q
  exact ⟨⟨c₀.station.ipv4Broadcasts, .ofConfig c₀, q⟩,
    { runs := linkConfigRuns_of_normal hrun
      kept := linkConfigKept_of_normal hkept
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

/-- Unconditional unchanged-clock direct `Link.address4` step under `LinkConfigRel`,
leaving Link-to-IP history `h` unchanged. -/
theorem LinkConfigRel.address4_step {c₀ : _root_.Link.Calls.Config}
    {s : StackDriven.LinkState} {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : LinkConfigRel c₀ s l h) (rq : fictionet_interface_packets.Address4Request) :
    ∃ s', Link.address4 StackEffect.Tx.linkMem s rq = ok s' ∧
      LinkConfigRel c₀ s' (l ++ [.directAddress4 (readAddress4Request rq)]) h := by
  obtain ⟨cs, body⟩ := rel
  obtain ⟨s', q', post⟩ := address4_spec_with_frame body.inv rq
  have hrun := post.run
  have hstep := post.step
  have hinv' := post.inv
  have hframe := post.frame
  have hqEq : q'.nd = cs.state.nd ∧ q'.arp = cs.state.arp := by
    cases rq with
    | Install a =>
      simp [_root_.Link.Calls.Step, readAddress4Request] at hstep
      subst hstep; split <;> exact ⟨rfl, rfl⟩
    | Withdraw a =>
      simp [_root_.Link.Calls.Step, readAddress4Request] at hstep
      subst hstep; exact ⟨rfl, rfl⟩
  let cs' : LinkConfigState := { cs with state := q' }
  have heff : effectiveConfig c₀ cs' = effectiveConfig c₀ cs := rfl
  have hstep' : LinkConfigStep c₀ cs (.directAddress4 (readAddress4Request rq)) cs' := ⟨hstep, rfl, rfl⟩
  have hNdEq : s'.nd = s.nd := by rw [hframe]
  have hNowEq : s'.now = s.now := by rw [hframe]
  have hOwedUpLenEq : s'.owed_up_len = s.owed_up_len := by rw [hframe]
  have hNbEq : s'.neighbours = s.neighbours := by rw [hframe]
  refine ⟨s', hrun, cs',
    { runs := .snoc body.runs hstep'
      kept := linkConfigKept_append_silent body.runs body.kept hstep' rfl rfl rfl rfl
      inv := hinv'
      solicit_at := solicitAtInv_of_rsFields (congrArg rsFields hNdEq) body.solicit_at
      cap_fresh := ⟨by
        have hcap := body.cap_fresh.1
        unfold ResolutionCapacity pendingArpCount pendingNdCount at hcap ⊢
        rwa [hOwedUpLenEq, hNbEq, hNdEq], by
        simpa [cs', heff, hqEq.2] using body.cap_fresh.2⟩
      quiet := by
        intro hsome hnm
        have := body.quiet (by simpa [cs', hNowEq, hqEq.1] using hsome) (by simpa [cs', hqEq.1] using hnm)
        simpa [cs', heff, hNowEq, hqEq.1] using this
      ns_late := by
        intro hdef p hp
        have := body.ns_late (by simpa [cs', hNowEq, hqEq.1] using hdef) p (by simpa [cs', hqEq.1] using hp)
        simpa [cs', hNowEq, hqEq.1] using this
      quiet_next := by
        intro hsome
        have := body.quiet_next (by simpa [cs', hNowEq, hqEq.1] using hsome)
        simpa [cs', heff, hNowEq, hqEq.1] using this }⟩

/-- Direct `Link.set_ipv4_broadcasts` under `LinkConfigRel` (any ARP table), made
while the Link's own clock may still be at an earlier `clock`: a poll with nothing due
leaves it there. `StateInv` at the later clock does not say that the free rows' requests are a
second old at the earlier one, so `spaced` does; without it the statement is false
(`PollEntryLinkClockUnspaced`). The step sets the station's broadcasts
and leaves the Link-to-IP history `h`. -/
theorem LinkConfigRel.set_ipv4_broadcasts_step_at {c₀ : _root_.Link.Calls.Config}
    {s : StackDriven.LinkState} {l : List LinkConfigEv} {h : LinkCrossed} {clock : U64}
    (rel : LinkConfigRel c₀ s l h) (early : clock.val ≤ s.now.val)
    (spaced : clock.val < s.now.val → EmptySpaced { s with now := clock }) (bs : Slice U32) :
    ∃ s', Link.set_ipv4_broadcasts StackEffect.Tx.linkMem { s with now := clock } bs = ok s' ∧
      LinkConfigRel c₀ { s' with now := s.now }
        (l ++ [.directSetIpv4Broadcasts ((bs.val.take (min s.broadcasts_capacity.val 4)).map bytes4)]) h := by
  obtain ⟨cs, body⟩ := rel
  obtain ⟨s0, hrun⟩ := LinkLayerTop.set_ipv4_broadcasts_returns { s with now := clock } bs body.inv.nb_used_bound.1
  let newBs := (bs.val.take (min s.broadcasts_capacity.val 4)).map bytes4
  obtain ⟨hKeeps, _, _⟩ := link_set_ipv4_broadcasts_keeps_parts hrun
  obtain ⟨hInv', hCap'⟩ := stateInv_set_ipv4_broadcasts_at body.inv early spaced hrun
  refine ⟨s0, hrun, ?_⟩
  let s' : StackDriven.LinkState := { s0 with now := s.now }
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
      inv := hInv''
      solicit_at := hSol'
      cap_fresh := ⟨hCap' body.cap_fresh.1, by
        simpa [cs', effectiveConfig, filterBroadcastArp, withBroadcasts] using body.cap_fresh.2⟩
      quiet := fun hsome hnm => by
        rw [hnow, hOverdueEq]
        exact body.quiet (by simpa [cs', hnow, filterBroadcastArp] using hsome) hnm
      ns_late := fun hdef p hp => by
        rw [hnow]
        exact body.ns_late (by simpa [cs', hnow, filterBroadcastArp] using hdef) p hp
      quiet_next := fun hsome => by
        rw [hnow, hOverdueEq]
        exact body.quiet_next (by simpa [cs', hnow, filterBroadcastArp] using hsome) }⟩

theorem LinkConfigRel.emptySpaced {c₀ : _root_.Link.Calls.Config}
    {s : StackDriven.LinkState} {l : List LinkConfigEv} {h : LinkCrossed} (rel : LinkConfigRel c₀ s l h) :
    EmptySpaced s :=
  let ⟨_, body⟩ := rel
  emptySpaced_at_of_stateInv body.inv (Nat.le_refl _) fun behind => absurd behind (Nat.lt_irrefl _)

/-- The same at the Link's own clock. -/
theorem LinkConfigRel.set_ipv4_broadcasts_step {c₀ : _root_.Link.Calls.Config}
    {s : StackDriven.LinkState} {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : LinkConfigRel c₀ s l h) (bs : Slice U32) :
    ∃ s', Link.set_ipv4_broadcasts StackEffect.Tx.linkMem s bs = ok s' ∧
      LinkConfigRel c₀ s'
        (l ++ [.directSetIpv4Broadcasts ((bs.val.take (min s.broadcasts_capacity.val 4)).map bytes4)]) h := by
  obtain ⟨s', hrun, after⟩ := rel.set_ipv4_broadcasts_step_at (clock := s.now) (Nat.le_refl _)
    (fun behind => absurd behind (Nat.lt_irrefl _)) bs
  have hrun : Link.set_ipv4_broadcasts StackEffect.Tx.linkMem s bs = ok s' := hrun
  have whole : ({ s' with now := s.now } : StackDriven.LinkState) = s' := by
    rw [← (link_set_ipv4_broadcasts_keeps_parts hrun).2.1]
  exact ⟨s', hrun, whole ▸ after⟩

/-- Unconditional unchanged-clock direct `discovery.Link.request` step at `s.now`
under `LinkConfigRel`, preserving FIFO report order and leaving Link-to-IP
history `h` unchanged. -/
theorem LinkConfigRel.request6_step {c₀ : _root_.Link.Calls.Config}
    {s : StackDriven.LinkState} {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : LinkConfigRel c₀ s l h) (rq : fictionet_interface_packets.AddressRequest) :
    ∃ s' own' reports, discovery.Link.request StackEffect.Tx.linkMem s s.now rq = ok s' ∧
      LinkConfigRel c₀ s' (l ++ [.directRequest6 s.now.val (readAddressRequest rq) own' reports]) h := by
  obtain ⟨cs, body⟩ := rel
  obtain ⟨s', own', reports, q', post⟩ := request_spec_with_capacity body.inv rq
  have hrun := post.run
  have hstep := post.step
  have hinv' := post.inv
  have hcap' := post.capacity body.cap_fresh.1
  have hsol' : SolicitAtInv s' := request_preserves_solicitAtInv hrun body.solicit_at
  have hclk : q'.arp.clock = s.now.val := by
    rcases hstep with ⟨_, _, _, ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩⟩ <;> rfl
  have hnow' : s'.now.val = s.now.val := by rw [← hinv'.clock_eq, hclk]
  have hrun_es : Machines.Rfc.Runs (fun x => x = cs.state)
      (_root_.Link.Calls.Step (effectiveConfig c₀ cs))
      [.request s.now.val (readAddressRequest rq) own' reports] q' :=
    runs_single hstep
  have hnodef : ∀ e ∈ [_root_.Link.Calls.Ev.request s.now.val (readAddressRequest rq) own' reports],
      ∀ t, e ≠ .deferred t := by
    intro e he t; simp at he; subst he; intro hc; cases hc
  have hclean : LinkLayerTop.CleanAt (effectiveConfig c₀ cs) s cs.state s'.now.val →
      LinkLayerTop.CleanAt (effectiveConfig c₀ cs) s' q' s'.now.val := by
    intro hcl
    rw [hnow'] at hcl ⊢
    have hown_valid : ∀ o ∈ cs.state.nd.own,
        _root_.Link.Nd.isUnspecified o.address = false ∧
        _root_.Link.Nd.isLoopback o.address = false ∧
        _root_.Link.Nd.isMulticast o.address = false := by
      intro o ho
      have hwf := LinkLayerNdWire.sender_wellFormed body.inv
      have hmem : (cs.state.nd.sender (effectiveConfig c₀ cs)).assigned o.address ∨
          (cs.state.nd.sender (effectiveConfig c₀ cs)).dadInProgress o.address := by
        unfold _root_.Link.Calls.NdState.sender _root_.Link.Calls.NdState.assigned
        cases hst : o.status with
        | assigned _ => left; exact List.any_eq_true.mpr ⟨o, ho, by simp [hst]⟩
        | tentative d =>
          right; dsimp only; unfold _root_.Link.Calls.NdState.tentative _root_.Link.Calls.NdState.test
          rw [Option.isSome_iff_exists]
          cases hf : cs.state.nd.own.findSome? _ with
          | some d' => exact ⟨d', rfl⟩
          | none => have := List.findSome?_eq_none_iff.mp hf o ho; simp [hst] at this
      exact hwf.addresses_ok o.address (hmem.elim Or.inl (fun hm => Or.inr (Or.inr hm)))
    obtain ⟨hnm', hnod'⟩ := step_request_preserves_not_overdue hstep hcl.1 hcl.2.1 hown_valid
    exact LinkLayerTop.cleanAt_of_not_overdue hinv' (le_of_eq hnow') hnm' hnod'
  have hquiet' : Quiet (effectiveConfig c₀ cs) s' q' :=
    Quiet.of_clean hrun_es body.inv body.quiet (le_of_eq hnow'.symm) hnodef hclean
  have hlate' : NsLate s' q' :=
    NsLate.of_runs hrun_es body.inv body.ns_late (le_of_eq hnow'.symm) hnodef
  have hqnext' : QuietNext (effectiveConfig c₀ cs) s' q' := by
    intro hsome hod
    rw [LinkLayerProgress.runs_keeps_deferrals hrun_es hnodef] at hsome
    have heq := body.inv.deferral_at_now (le_of_eq hnow'.symm) hsome
    rw [heq] at hsome hod
    exact body.quiet_next hsome (LinkLayerProgress.runs_overdue_next_back hrun_es hnodef
      (by rw [body.inv.timerSlack_eq]; decide) body.inv.clock_eq (by rw [hinv'.clock_eq, heq])
      hsome (linkConfigRuns_nsKind body.runs) (linkConfigRuns_ownNodup body.runs) hod)
  have hfresh' : ∀ ea ∈ q'.arp.table, q'.arp.clock < ea.2 + (effectiveConfig c₀ cs).station.timeout := by
    have htbl : q'.arp.table = cs.state.arp.table := by
      rcases hstep with ⟨_, _, _, ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩⟩ <;> rfl
    rw [htbl, hclk, ← body.inv.clock_eq]
    exact body.cap_fresh.2
  let cs' : LinkConfigState := { cs with state := q' }
  have hstep' : LinkConfigStep c₀ cs (.directRequest6 s.now.val (readAddressRequest rq) own' reports) cs' :=
    ⟨hstep, rfl, rfl⟩
  exact ⟨s', own', reports, hrun, cs',
    { runs := .snoc body.runs hstep'
      kept := linkConfigKept_append_silent body.runs body.kept hstep' rfl rfl rfl rfl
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
    {s s' : StackDriven.LinkState} {l : List LinkConfigEv} {es : List _root_.Link.Calls.Ev}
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
    (hclean : LinkLayerTop.CleanAt (effectiveConfig c₀ cs) s cs.state s'.now.val →
      LinkLayerTop.CleanAt (effectiveConfig c₀ cs) s' q' s'.now.val) :
    ∃ (es_all : List _root_.Link.Calls.Ev) (qf : _root_.Link.Calls.State),
      LinkConfigRelBody c₀ s' (l ++ es_all.map LinkConfigEv.normal) (h ++ xs)
        { cs with state := qf } := by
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
  have hlateF : NsLate s' qf := NsLate.of_runs hrun_all body.inv body.ns_late hnow hnodef_all
  have hqnextF : QuietNext (effectiveConfig c₀ cs) s' qf := by
    intro hsome hod
    rw [LinkLayerProgress.runs_keeps_deferrals hrun_all hnodef_all] at hsome
    have heq := body.inv.deferral_at_now hnow hsome
    rw [heq] at hsome hod
    exact body.quiet_next hsome (LinkLayerProgress.runs_overdue_next_back hrun_all hnodef_all
      (by rw [body.inv.timerSlack_eq]; decide) body.inv.clock_eq (by rw [flPost.inv.clock_eq, heq])
      hsome (linkConfigRuns_nsKind body.runs) (linkConfigRuns_ownNodup body.runs) hod)
  exact ⟨es ++ esf, qf,
    { runs := linkConfigRuns_append_normal body.runs hrun_all
      kept := hkept_all
      inv := flPost.inv
      solicit_at := hsol'
      cap_fresh := ⟨hcap', flPost.fresh⟩
      quiet := flPost.quiet
      ns_late := hlateF
      quiet_next := hqnextF }⟩

#print axioms LinkConfigRel.pending_reports_eq
#print axioms LinkConfigRel.of_topRel
#print axioms LinkConfigRel.address4_step
#print axioms LinkConfigRel.set_ipv4_broadcasts_step
#print axioms LinkConfigRel.request6_step
#print axioms LinkConfigRelBody.normal_extend

end StackGlue.Poll
