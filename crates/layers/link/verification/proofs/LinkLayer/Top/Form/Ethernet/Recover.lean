import LinkLayer.Effect.Unblocked
import LinkLayer.Lemmas.Nd.Bridge.Base.ClockConst
import LinkLayer.Top.Deps.CallStart
import LinkLayer.Top.Deps.Mark
import LinkLayer.Top.Deps.Wake
import LinkLayer.Top.Form.Ethernet.Rel
import LinkLayer.Top.Form.Finish
import LinkLayer.Top.Form.Missed

/-! # When a log of Ethernet with IPv6 can still be finished

`linkConfig_not_overdue_finishes`: with no deadline missed, the link's own events finish the log.
`finish_linkConfigRel` turns a step of the invariant into a step of `LinkConfigRel`. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_link
open LinkLayerState LinkLayerTop LinkLayerArp LinkLayerNdCore LinkLayerNdBridge LinkDriven LinkEffect
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerForm

variable {lm : _root_.Link.Calls.LinkMemory}

/-- `linkConfigRfc c₀` clock at `(l, now)` matches `max s.now (min now (U64.max - 1))`. -/
theorem linkConfig_clock_eq_max {c₀ : _root_.Link.Calls.Config}
    {s : lm.State} {l : List LinkConfigEv} {cs : LinkConfigState}
    (hrun : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs)
    (inv : StateInv (effectiveConfig c₀ cs) s cs.state) (now : U64) :
    (linkConfigRfc c₀).clock l now = max s.now.val (min now.val (U64.max - 1)) := by
  simp only [Machines.Rfc.clock, Machines.callTime, ← linkConfigRuns_clock_eq_latest hrun, inv.clock_eq]
  omega

/-- A `linkConfigRfc c₀` state with any dropped owed NA cannot recover at any `t ≥ s.now`. -/
theorem linkConfig_dropped_not_recoverable {c₀ : _root_.Link.Calls.Config}
    {s : lm.State} {l : List LinkConfigEv} {cs : LinkConfigState}
    (inv : StateInv (effectiveConfig c₀ cs) s cs.state)
    (hrun : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs)
    {dropped live : List _root_.Link.Calls.Solicited}
    (hperm : cs.state.nd.owedNa.Perm (dropped ++ live))
    (hdrop : ∀ x ∈ dropped, (cs.state.nd.assigned x.target = true ∧
        (cs.state.nd.own.any fun o => o.address == x.target && o.anycast) = true) ∧
      (cs.state.nd.missedDeadline = true ∨
        (isUnspecified x.ip.src = true ∨
          (cs.state.nd.cache x.ip.src).any (·.reach != .incomplete) = true) ∧
        x.received + 1000 < s.now.val ∧
          ∀ t, s.now.val ≤ t + 1 → cs.state.nd.deferrals t = none))
    {x : _root_.Link.Calls.Solicited} (hx : x ∈ dropped) :
    ∀ t, s.now.val ≤ t → ¬ (linkConfigRfc c₀).Recoverable l t := by
  intro t ht
  rcases hdrop x hx with ⟨⟨-, hany⟩, hm | ⟨hready, hlt, hnod⟩⟩
  · exact linkConfig_missedDeadline_not_recoverable hrun hm t
  · have hod : cs.state.nd.Overdue (effectiveConfig c₀ cs) t := by
      refine ⟨inv.ipv6_enabled, Or.inr (Or.inr (Or.inr (Or.inl ⟨x, ?_, hany, hready, ?_, ?_⟩)))⟩
      · exact hperm.mem_iff.mpr (List.mem_append_left live hx)
      · have hmax : maxAnycastDelayTime = 1000 := rfl; omega
      · rintro ⟨s', hs', -⟩; rw [hnod (t - 1) (by omega)] at hs'; cases hs'
    exact linkConfig_overdue_not_recoverable hrun hod (fun y hy => hnod y (by omega))

/-- Link's own events finish any clean `StateInv` state at `clock ≤ t`. -/
theorem linkConfig_not_overdue_finishes {c₀ : _root_.Link.Calls.Config}
    {s : lm.State} {cs : LinkConfigState} {t : Nat}
    (inv : StateInv (effectiveConfig c₀ cs) s cs.state)
    (hnm : cs.state.nd.missedDeadline = false)
    (hnod : ¬ cs.state.nd.Overdue (effectiveConfig c₀ cs) t)
    (hclk : cs.state.arp.clock ≤ t)
    {live : List _root_.Link.Calls.Solicited}
    (hperm : cs.state.nd.owedNa.Perm live)
    (hnodrop : List.Forall₂ (NdNaRel (effectiveConfig c₀ cs) cs.state s.address)
      (owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)) live) :
    Finishes c₀ cs t := by
  obtain ⟨ext, fin, post⟩ := LinkLayerProgress.settled_finishes inv hnm hnod hclk hperm hnodrop
  exact ⟨ext, fin, post.own, post.from_at, post.runs, post.done⟩

/-- `At` for mapped normal events from per-event time bounds. -/
theorem linkConfig_at_of_normal_time_eq {c₀ : _root_.Link.Calls.Config}
    {cs : LinkConfigState} {t : Nat} {es : List _root_.Link.Calls.Ev}
    (ht : ∀ e ∈ es, (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).time e = none ∨
      (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).time e = some t) :
    (linkConfigRfc c₀).At t (es.map LinkConfigEv.normal) := by
  intro ev hev t' ht'
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hev
  change (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).time e = some t' at ht'
  rcases ht e he with h | h
  · rw [h] at ht'; cases ht'
  · rw [h] at ht'; exact Option.some.inj ht'.symm

/-- `OnTime` for mapped normal extensions under `linkConfigRfc c₀` from `SettledAt` preservation. -/
theorem linkConfig_onTime_of_cleanAt {c₀ : _root_.Link.Calls.Config}
    {s s' : lm.State} {l : List LinkConfigEv} {es : List _root_.Link.Calls.Ev}
    {cs : LinkConfigState} {q' : _root_.Link.Calls.State} {t t' : Nat}
    (hrun : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs)
    (hrun_es : Machines.Rfc.Runs (fun x => x = cs.state)
      (_root_.Link.Calls.Step (effectiveConfig c₀ cs)) es q')
    (inv : StateInv (effectiveConfig c₀ cs) s cs.state)
    (inv' : StateInv (effectiveConfig c₀ cs) s' q')
    (quiet : Quiet (effectiveConfig c₀ cs) s cs.state)
    (hclk_pre : s.now.val ≤ t') (hclk_post : q'.arp.clock ≤ t)
    (hclean : LinkLayerTop.SettledAt (effectiveConfig c₀ cs) s cs.state t' →
      LinkLayerTop.SettledAt (effectiveConfig c₀ cs) s' q' t) :
    Machines.Calls.OnTime (linkConfigRfc c₀) l (es.map LinkConfigEv.normal) t t' := by
  intro hrec
  have hnm : cs.state.nd.missedDeadline = false := by
    cases hm : cs.state.nd.missedDeadline
    · rfl
    · exact absurd hrec (linkConfig_missedDeadline_not_recoverable hrun hm t')
  have hnod : ¬ cs.state.nd.Overdue (effectiveConfig c₀ cs) t' := fun hod =>
    linkConfig_overdue_not_recoverable hrun hod
      (no_deferral_of_quiet inv quiet hnm hclk_pre hod) hrec
  obtain ⟨dropped, live, hperm, hdrop, hlive⟩ := inv.owed_nd_rel
  have hdrop_nil : dropped = [] := by
    cases hd : dropped with
    | nil => rfl
    | cons x rest =>
      exfalso
      exact linkConfig_dropped_not_recoverable inv hrun hperm hdrop
        (by rw [hd]; exact List.mem_cons_self) t' hclk_pre hrec
  rw [hdrop_nil, List.nil_append] at hperm
  obtain ⟨hnm', hnod', live', hperm', hlive'⟩ := hclean ⟨hnm, hnod, live, hperm, hlive⟩
  exact (linkConfig_not_overdue_finishes (cs := { cs with state := q' })
    inv' hnm' hnod' hclk_post hperm' hlive').recoverable (linkConfigRuns_append_normal hrun hrun_es)

/-- Result bundle returned by `finish_linkConfigRel`. -/
structure FinishLinkConfigPost (c₀ : _root_.Link.Calls.Config)
    (s s' : lm.State) (l : List LinkConfigEv) (cs : LinkConfigState)
    (now : U64) (h xs : LinkCrossed) (q' : _root_.Link.Calls.State)
    (es es_all : List _root_.Link.Calls.Ev) (q_fin : _root_.Link.Calls.State) : Prop where
  runs : Machines.Rfc.Runs (fun x => x = cs.state)
    (_root_.Link.Calls.Step (effectiveConfig c₀ cs)) es_all q_fin
  body : LinkConfigRelBody c₀ s' (l ++ es_all.map LinkConfigEv.normal) (h ++ xs) { cs with state := q_fin }
  rel : LinkConfigRel c₀ s' (l ++ es_all.map LinkConfigEv.normal) (h ++ xs)
  at_time : (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) (es_all.map LinkConfigEv.normal)
  on_time : Machines.Calls.OnTime (linkConfigRfc c₀) l (es_all.map LinkConfigEv.normal)
    ((linkConfigRfc c₀).clock l now) ((linkConfigRfc c₀).clock l now)
  inv : StateInv (effectiveConfig c₀ cs) s' q_fin
  late : NsLate s' q_fin
  solicit_at : SolicitAtInv s'
  table_sublist : q_fin.arp.table.Sublist q'.arp.table
  asked_eq : q_fin.arp.asked = q'.arp.asked
  table_fresh : ∀ ea ∈ q_fin.arp.table, q_fin.arp.clock < ea.2.merged + (effectiveConfig c₀ cs).station.timeout
  clean : LinkLayerTop.SettledAt (effectiveConfig c₀ cs) s cs.state (max s.now.val (min now.val (U64.max - 1))) →
    LinkLayerTop.SettledAt (effectiveConfig c₀ cs) s' q_fin (max s.now.val (min now.val (U64.max - 1)))
  clean_from : ∀ t, q'.arp.clock ≤ t → LinkLayerTop.SettledAt (effectiveConfig c₀ cs) s' q' t →
    LinkLayerTop.SettledAt (effectiveConfig c₀ cs) s' q_fin t
  /-- After the events of the call only expired pairs go. -/
  flushed : ∃ last, es_all = es ++ last ∧ ∀ e ∈ last, KeepsPlaces e

/-- After the record `l`, the events `es` give at most one neighbour's place away: for a neighbour that a
message among them names and that had no entry before (`PlacesForHeard`). -/
def LinkPlacesForHeard (c₀ : _root_.Link.Calls.Config) (l es : List LinkConfigEv) : Prop :=
  ∃ events, es = events.map .normal ∧ PlacesForHeard (fun pre x => ∃ cs,
    Machines.Rfc.Runs (fun y => y = linkConfigInit c₀) (LinkConfigStep c₀) (l ++ pre.map .normal) cs ∧
      cs.state.nd.cache x = none) events

theorem FinishLinkConfigPost.places {c₀ : _root_.Link.Calls.Config}
    {s s' : lm.State} {l : List LinkConfigEv} {cs : LinkConfigState}
    {now : U64} {h xs : LinkCrossed} {before after : _root_.Link.Calls.State}
    {own events : List _root_.Link.Calls.Ev}
    (post : FinishLinkConfigPost c₀ s s' l cs now h xs before own events after)
    (started : LinkConfigRelBody c₀ s l h cs)
    (places : PlacesForHeard (AbsentAfter (effectiveConfig c₀ cs) cs.state) own) :
    LinkPlacesForHeard c₀ l (events.map .normal) := by
  obtain ⟨last, rfl, keep⟩ := post.flushed
  exact ⟨_, rfl, (places.append keep).mono fun _ _ ⟨_, run, new⟩ =>
    ⟨_, linkConfigRuns_append_normal started.runs run, new⟩⟩

/-- Expiry at the end of the call keeps each remaining pair and each request time
in the very run used by the returned Link relation. -/
theorem FinishLinkConfigPost.arp_record {c₀ : _root_.Link.Calls.Config}
    {s s' : lm.State} {l : List LinkConfigEv} {cs : LinkConfigState}
    {now : U64} {h xs : LinkCrossed} {before after : _root_.Link.Calls.State}
    {own events : List _root_.Link.Calls.Ev}
    (post : FinishLinkConfigPost c₀ s s' l cs now h xs before own events after)
    (held : ∀ entry ∈ before.arp.table, ArpEntryHasRow s' entry)
    (requests : ArpRequestsRecorded s' before) :
    LinkArpTableHeld c₀ s' (l ++ events.map LinkConfigEv.normal) ∧
      ArpRequestsRecorded s' after := by
  refine ⟨⟨_, post.body.runs, fun entry member => held entry (post.table_sublist.subset member)⟩, ?_⟩
  intro row member at_ asked
  rw [post.asked_eq]
  exact requests row member at_ asked

/-- If the native call keeps the rows and its RFC run only removes pairs, advancing
the clock and expiring entries keeps the reached ARP record. -/
theorem FinishLinkConfigPost.arp_record_of_unchanged_rows {c₀ : _root_.Link.Calls.Config}
    {s s' : lm.State} {l : List LinkConfigEv} {cs : LinkConfigState}
    {now : U64} {h xs : LinkCrossed} {before after : _root_.Link.Calls.State}
    {own events : List _root_.Link.Calls.Ev}
    (post : FinishLinkConfigPost c₀ s s' l cs now h xs before own events after)
    (started : LinkConfigRelBody c₀ s l h cs) (rows : s'.neighbours = s.neighbours)
    (table : before.arp.table.Sublist cs.state.arp.table)
    (asked : before.arp.asked = cs.state.arp.asked) (within : s'.now.val < U64.max) :
    (LinkArpTableHeld c₀ s l → LinkArpTableHeld c₀ s' (l ++ events.map .normal)) ∧
    (LinkArpRequestsRecorded c₀ s l → LinkArpRequestsRecorded c₀ s' (l ++ events.map .normal)) := by
  have keep : s'.keep_ms = s.keep_ms :=
    UScalar.eq_of_val_eq (post.inv.station_timeout.symm.trans started.inv.station_timeout)
  constructor
  · intro pairs
    exact ⟨_, post.body.runs, started.inv.arp_table_held_of_fresh_sublist
      (pairs.read started.runs) post.inv rows keep (post.table_sublist.trans table) post.table_fresh within⟩
  · intro requests
    refine ⟨_, post.body.runs, fun row member at_ request => ?_⟩
    rw [post.asked_eq, asked]
    exact (requests.read started.runs).same (congrArg (·.val) rows) row member at_ request

/-- Generic timed-step packager for `LinkConfigRel`: appends `flush_expired_clean`
to produce `LinkConfigRel`, `At`, and `OnTime` at `linkConfigRfc c₀`. -/
theorem finish_linkConfigRel {c₀ : _root_.Link.Calls.Config}
    {s s' : lm.State} {l : List LinkConfigEv} {es : List _root_.Link.Calls.Ev}
    {cs : LinkConfigState} {q' : _root_.Link.Calls.State} {now : U64}
    {h xs : LinkCrossed}
    (body : LinkConfigRelBody c₀ s l h cs)
    (hrun_es : Machines.Rfc.Runs (fun x => x = cs.state)
      (_root_.Link.Calls.Step (effectiveConfig c₀ cs)) es q')
    (hb : es.flatMap (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).below =
      Machines.Calls.tookBelow linkReading h xs)
    (ha : es.flatMap (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).above =
      Machines.Calls.tookAbove linkReading h xs)
    (hu : List.Forall₂ linkReading.up (Machines.Calls.ups xs)
      (es.flatMap (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).up))
    (hd : List.Forall₂ linkReading.down (Machines.Calls.downs xs)
      (es.flatMap (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).down))
    (htime : ∀ e ∈ es, (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).time e = none ∨
      (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).time e =
        some (max s.now.val (min now.val (U64.max - 1))))
    (inv' : StateInv (effectiveConfig c₀ cs) s' q') (hsol' : SolicitAtInv s')
    (hcap' : ResolutionCapacity s')
    (hclk_eq : q'.arp.clock = max s.now.val (min now.val (U64.max - 1)))
    (hclean : LinkLayerTop.SettledAt (effectiveConfig c₀ cs) s cs.state (max s.now.val (min now.val (U64.max - 1))) →
      LinkLayerTop.SettledAt (effectiveConfig c₀ cs) s' q' (max s.now.val (min now.val (U64.max - 1))))
    {t : Nat} (puts : LinkLayerProgress.PutsOff t cs.state.nd es)
    (hxs : ∀ t, Machines.Calls.Ev.deferred t ∉ xs := by
      intro t hmem
      simp [deferred_not_mem_pulled, deferred_not_mem_answer] at hmem)
    (plain : NoFrame xs ∨ ∀ e ∈ es, PlainFrame e := by exact .inl (by simp [NoFrame])) :
    ∃ es_all q_fin, FinishLinkConfigPost c₀ s s' l cs now h xs q' es es_all q_fin := by
  have hN : s'.now.val = max s.now.val (min now.val (U64.max - 1)) := by
    rw [← inv'.clock_eq, hclk_eq]
  have hnodef : ∀ e ∈ es, ∀ t, e ≠ .deferred t := no_deferred_of_below hb hxs
  have quiet' : Quiet (effectiveConfig c₀ cs) s' q' :=
    Quiet.of_clean hrun_es body.inv body.quiet (by rw [hN]; exact le_max_left _ _)
      hnodef (by rw [hN]; exact hclean)
  obtain ⟨esf, qf, flPost⟩ := flush_expired_clean inv' quiet'
  have hrun_all : Machines.Rfc.Runs (fun x => x = cs.state)
      (_root_.Link.Calls.Step (effectiveConfig c₀ cs)) (es ++ esf) qf :=
    runs_append hrun_es flPost.runs
  have hkept_all : Machines.Calls.Kept (linkConfigRfc c₀) linkReading
      (l ++ (es ++ esf).map LinkConfigEv.normal) (h ++ xs) := by
    apply linkConfigKept_extend_normal body.runs hrun_all body.kept
    · rw [List.flatMap_append, hb,
        List.flatMap_eq_nil_iff.mpr (fun e he => (flPost.silent e he).below_nil), List.append_nil]
    · rw [List.flatMap_append, ha,
        List.flatMap_eq_nil_iff.mpr (fun e he => (flPost.silent e he).above_nil), List.append_nil]
    · rw [List.flatMap_append,
        List.flatMap_eq_nil_iff.mpr (fun e he => (flPost.silent e he).up_nil), List.append_nil]
      exact hu
    · rw [List.flatMap_append,
        List.flatMap_eq_nil_iff.mpr (fun e he => (flPost.silent e he).down_nil), List.append_nil]
      exact hd
  have hclk := linkConfig_clock_eq_max body.runs body.inv now
  have hat_all : (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now)
      ((es ++ esf).map LinkConfigEv.normal) := by
    rw [hclk]
    apply linkConfig_at_of_normal_time_eq
    intro e he
    rcases List.mem_append.mp he with h1 | h2
    · exact htime e h1
    · exact Or.inr (by rw [(flPost.silent e h2).time_eq, hclk_eq])
  have hclean_all : LinkLayerTop.SettledAt (effectiveConfig c₀ cs) s cs.state
      (max s.now.val (min now.val (U64.max - 1))) →
      LinkLayerTop.SettledAt (effectiveConfig c₀ cs) s' qf (max s.now.val (min now.val (U64.max - 1))) :=
    fun hcl => flPost.clean (max s.now.val (min now.val (U64.max - 1))) (le_of_eq hclk_eq) (hclean hcl)
  have hon_all : Machines.Calls.OnTime (linkConfigRfc c₀) l
      ((es ++ esf).map LinkConfigEv.normal)
      ((linkConfigRfc c₀).clock l now) ((linkConfigRfc c₀).clock l now) := by
    rw [hclk]
    exact linkConfig_onTime_of_cleanAt body.runs hrun_all body.inv flPost.inv body.quiet
      (le_max_left _ _) (by rw [flPost.clock_eq, hclk_eq]) hclean_all
  have hnodef_all : ∀ e ∈ es ++ esf, ∀ t, e ≠ .deferred t := fun e he => by
    rcases List.mem_append.mp he with h1 | h2
    · exact hnodef e h1
    · exact LinkLayerProgress.no_deferred_of_below_nil (fun x hx => (flPost.silent x hx).below_nil) e h2
  have lateF : NsLate s' qf :=
    NsLate.of_runs hrun_all body.inv body.ns_late (by rw [hN]; exact le_max_left _ _) hnodef_all (puts.append esf)
  have qnextF : QuietNext (effectiveConfig c₀ cs) s' qf := by
    intro hsome hod
    rw [LinkLayerProgress.runs_keeps_deferrals hrun_all hnodef_all] at hsome
    have heq := body.inv.deferral_at_now (by rw [hN]; exact le_max_left _ _) hsome
    rw [heq] at hsome hod
    exact body.quiet_next hsome (LinkLayerProgress.runs_overdue_next_back hrun_all hnodef_all (puts.append esf)
      (by rw [body.inv.timerSlack_eq]; decide) body.inv.clock_eq (by rw [flPost.inv.clock_eq, heq])
      hsome (linkConfigRuns_nsKind body.runs) (linkConfigRuns_ownNodup body.runs) hod)
  let bodyF : LinkConfigRelBody c₀ s' (l ++ (es ++ esf).map LinkConfigEv.normal) (h ++ xs)
      { cs with state := qf } :=
    { runs := linkConfigRuns_append_normal body.runs hrun_all
      kept := hkept_all
      plain := body.plain.extend fun e there => (List.mem_append.mp there).elim (plainFrame_of_crossed hb hd plain e)
        fun last => plainFrame_of_silent (flPost.silent e last).below_nil (flPost.silent e last).down_nil
      inv := flPost.inv
      solicit_at := hsol'
      cap_fresh := ⟨hcap', flPost.fresh⟩
      quiet := flPost.quiet
      ns_late := lateF
      quiet_next := qnextF }
  exact ⟨es ++ esf, qf,
    { runs := hrun_all
      body := bodyF
      rel := ⟨{ cs with state := qf }, bodyF⟩
      at_time := hat_all
      on_time := hon_all
      inv := flPost.inv
      late := lateF
      solicit_at := hsol'
      table_sublist := flPost.table_sublist
      asked_eq := flPost.asked_eq
      table_fresh := flPost.fresh
      clean := hclean_all
      clean_from := flPost.clean
      flushed := ⟨esf, rfl, fun e there => by obtain ⟨_, _, rfl⟩ := flPost.flushes e there; trivial⟩ }⟩

/-- The end of a call at `now`: it started at `now1`, did `es`, and leaves `LinkConfigRel`. -/
theorem finish_linkConfigCall {c₀ : _root_.Link.Calls.Config}
    {s s' : lm.State} {l : List LinkConfigEv} {es es1 : List _root_.Link.Calls.Ev}
    {cs : LinkConfigState} {q1 q' : _root_.Link.Calls.State} {now now1 : U64}
    {h xs : LinkCrossed}
    (body : LinkConfigRelBody c₀ s l h cs)
    (start : CallStart (effectiveConfig c₀ cs) s cs.state now1 q1 es1)
    (clock : now1.val = max s.now.val (min now.val (U64.max - 1)))
    (runs : Machines.Rfc.Runs (fun x => x = q1) (_root_.Link.Calls.Step (effectiveConfig c₀ cs)) es q')
    (below : es.flatMap (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).below =
      Machines.Calls.tookBelow linkReading h xs)
    (above : es.flatMap (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).above =
      Machines.Calls.tookAbove linkReading h xs)
    (up : List.Forall₂ linkReading.up (Machines.Calls.ups xs)
      (es.flatMap (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).up))
    (down : List.Forall₂ linkReading.down (Machines.Calls.downs xs)
      (es.flatMap (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).down))
    (times : ∀ e ∈ es, (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).time e = none ∨
      (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).time e = some now1.val)
    (inv : StateInv (effectiveConfig c₀ cs) s' q') (solicit : SolicitAtInv s')
    (capacity : ResolutionCapacity s')
    (clean : LinkLayerTop.CleanAt (effectiveConfig c₀ cs) { s with now := now1 } q1 now1.val →
      LinkLayerTop.CleanAt (effectiveConfig c₀ cs) s' q' now1.val)
    (undeferred : ∀ t, Machines.Calls.Ev.deferred t ∉ xs := by
      intro t member
      simp [deferred_not_mem_pulled, deferred_not_mem_answer] at member)
    (plain : NoFrame xs ∨ ∀ e ∈ es, PlainFrame e := by exact .inl (by simp [NoFrame])) :
    ∃ es_all q_fin, FinishLinkConfigPost c₀ s s' l cs now h xs q' (es1 ++ es) es_all q_fin := by
  refine finish_linkConfigRel body (runs_append start.runs runs)
    (by rwa [List.flatMap_append, start.below_nil, List.nil_append])
    (by rwa [List.flatMap_append, start.above_nil, List.nil_append])
    (by rwa [List.flatMap_append, start.up_nil, List.nil_append])
    (by rwa [List.flatMap_append, start.down_nil, List.nil_append])
    (fun e member => ?_) inv solicit capacity
    ((LinkLayerNdBridge.runs_clock_const runs times (by rw [start.arp])).trans clock)
    (fun settled => ?_) (start.puts.append es) undeferred
    (plain.imp_right fun ok e member => (List.mem_append.mp member).elim
      (fun first => plainFrame_of_silent (start.silent e first).below_nil (start.silent e first).down_nil) (ok e))
  · rw [← clock]
    exact (List.mem_append.mp member).elim (fun first => .inr (start.silent e first).time_eq) (times e)
  · rw [← clock] at settled ⊢
    exact (clean (start.clean settled)).settled

/-- Updating only `s.deferred` preserves `LinkConfigRel` under the same bounds as `TopRel.mark`. -/
theorem LinkConfigRel.mark {c₀ : _root_.Link.Calls.Config}
    {s : lm.State} {l : List LinkConfigEv} {h : LinkCrossed}
    (hrel : LinkConfigRel c₀ s l h) (d : When)
    (hd : ∀ t : U64, d = .At t → t.val ≤ s.now.val)
    (hl : ∀ t : U64, d = .At t → s.last_deferral = .At t) :
    LinkConfigRel c₀ { s with deferred := d } l h := by
  obtain ⟨cs, body⟩ := hrel
  exact ⟨cs, { body with inv := StateInv.mark body.inv d hd hl }⟩

/-- `MeetsRfc.unblocked` for `LinkConfigRel c₀`. -/
theorem linkConfigRel_unblocked_spec {c₀ : _root_.Link.Calls.Config}
    {s : lm.State} {l : List LinkConfigEv} {h : LinkCrossed}
    (hrel : LinkConfigRel c₀ s l h) :
    ∃ s', lm.layer.unblocked s = ok s' ∧ LinkConfigRel c₀ s' l h :=
  ⟨_, LinkEffect.unblocked_eq lm.mem s,
    hrel.mark .Never (fun _ hn => nomatch hn) (fun _ hn => nomatch hn)⟩

/-- Quiescence (`wake = U64.max ∧ Recoverable → Finished`) for `LinkConfigRel c₀`. -/
theorem linkConfigRel_quiescent_finished {c₀ : _root_.Link.Calls.Config}
    {s : lm.State} {l : List LinkConfigEv} {cs : LinkConfigState}
    (inv : StateInv (effectiveConfig c₀ cs) s cs.state)
    (hrun : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs)
    {w : U64} (hw : lm.layer.wake s = ok w) (hw_max : w.val = U64.max)
    (htable_fresh : ∀ ea ∈ cs.state.arp.table,
      cs.state.arp.clock < ea.2.merged + (effectiveConfig c₀ cs).station.timeout)
    (hrec : (linkConfigRfc c₀).Recoverable l ((linkConfigRfc c₀).latest l)) :
    (linkConfigRfc c₀).Finished l := by
  have howed0 : s.owed_len.val = 0 := (LinkLayerProgress.quiescent_owed_empty hw hw_max).1
  have hclk_le : s.now.val ≤ (linkConfigRfc c₀).latest l := by
    rw [← inv.clock_eq, linkConfigRuns_clock_eq_latest hrun]
  have hnm : cs.state.nd.missedDeadline = false := by
    cases hm : cs.state.nd.missedDeadline
    · rfl
    · exact absurd hrec (linkConfig_missedDeadline_not_recoverable hrun hm _)
  obtain ⟨dropped, live, hperm, hdrop, hlive⟩ := inv.owed_nd_rel
  have hdrop_nil : dropped = [] := by
    cases hd : dropped with
    | nil => rfl
    | cons x rest =>
      exfalso
      exact linkConfig_dropped_not_recoverable inv hrun hperm hdrop
        (by rw [hd]; exact List.mem_cons_self) _ hclk_le hrec
  rw [hdrop_nil, List.nil_append] at hperm
  exact ⟨cs, hrun,
    LinkLayerProgress.quiescent_finished_state inv hw hw_max howed0 hnm hperm hlive htable_fresh⟩

end LinkLayerForm
