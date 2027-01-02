import LinkLayer.Effect.Entry
import LinkLayer.Top.Deps.CallRan
import LinkLayer.Top.Form.PacketsUp
import LinkLayer.Top.Form.EventSetting
import LinkLayer.Top.Deps.Deferred
import LinkLayer.Top.Form.Ethernet.Deferral

/-! # `emit`, `unsent` and `deferred` on Ethernet with IPv6 -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerTop LinkEffect LinkDriven
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerForm

variable {lm : _root_.Link.Calls.LinkMemory}

/-- `deferred` on `LinkConfigRel c₀`: marks the link at its current clock and
records the single `.normal (.deferred N)` event satisfying `DeferredThen`. -/
theorem linkConfig_deferred_keeps {c₀ : _root_.Link.Calls.Config}
    {s' : lm.State} {l : List LinkConfigEv} {h : LinkCrossed} {now : U64}
    (rq : fictionet_interface_frames.Device)
    (hle : min now.val (U64.max - 1) ≤ s'.now.val)
    (hrel : LinkConfigRel c₀ s' l h)
    (hfresh : ∀ out ∈ owedNds (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8),
      ∀ t0 : U64, out.anycast_at = .At t0 →
        s'.now.val < t0.val + 1001 ∨ LinkEffect.deferredBefore s' s'.now = true)
    (settled : LinkLayerNdBridge.Settled s') :
    ∃ s'' es', lm.layer.deferred s' now = ok s'' ∧
      Machines.Calls.DeferredThen (linkConfigRfc c₀) linkReading (LinkConfigRel c₀) s'' l es' h rq now ∧
      (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) es' ∧
      Machines.Calls.OnTime (linkConfigRfc c₀) l es'
        ((linkConfigRfc c₀).clock l now) ((linkConfigRfc c₀).clock l now) ∧
      ∀ e ∈ es', ¬ e.IsSetting := by
  obtain ⟨cs, body⟩ := hrel
  let c := effectiveConfig c₀ cs
  have inv : StateInv c s' cs.state := body.inv
  have hnot : ¬ (Machines.callNow now > s'.now) := by
    intro hgt; have hlt : s'.now.val < (Machines.callNow now).val := hgt
    rw [Machines.callNow_val] at hlt; omega
  have hadv : LinkEffect.advancedLink s' now = s' := by
    simp only [LinkEffect.advancedLink, LinkEffect.advancedNow, hnot, ↓reduceIte]
  have hclk : (linkConfigRfc c₀).clock l now = s'.now.val := by
    rw [linkConfig_clock_eq_max body.runs inv now]; omega
  let N := s'.now.val
  obtain ⟨_, body'', onTime, -⟩ := body.deferral settled (s' := LinkEffect.markDeferred s') rfl rfl le_rfl rfl body.solicit_at
    (body.cap_fresh.1.frame rfl rfl le_rfl) id (fun src m missed => inv.markDeferred src m missed hfresh) now
  refine ⟨LinkEffect.markDeferred s', [.normal (.deferred N)], ?_,
    ⟨⟨_, body''⟩, Or.inr ⟨.normal (.deferred N), rfl, ⟨N, rfl⟩, by rw [hclk]; rfl, ?_⟩⟩,
    linkConfig_at_of_normal_time_eq (cs := cs) (es := [.deferred N]) (fun e he => by
      simp only [List.mem_singleton] at he; subst he; exact Or.inr (by rw [hclk]; rfl)), by rwa [hclk], by simp⟩
  · change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.deferred lm.mem s' now = _
    rw [LinkEffect.deferred_eq, hadv]
  · intro e hw
    cases e with
    | normal e' =>
      cases e' <;> simp only [linkConfigRfc, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at hw <;>
        exact ⟨by simp [linkConfigRfc, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps],
          fun o ho => by
            simp [linkConfigRfc, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at ho
            subst ho; exact asks_frame rq _⟩
    | directAddress4 _ | directSetIpv4Broadcasts _ | directRequest6 _ _ _ _
    | directSetAddress _ | directLearn4 _ _ _ => cases hw

section Planned

variable {c₀ : _root_.Link.Calls.Config} {s s' : lm.State} {l : List LinkConfigEv} {h : LinkCrossed} {now : U64}
  {hd : fictionet_core.layer.Header fictionet_interface_frames.Device}

/-- A call at `now` leaves the link in its relation to the log, and logs no setting. -/
theorem finish_linkConfigRan {cs : LinkConfigState} {q1 q' : _root_.Link.Calls.State} {es es1 : List _root_.Link.Calls.Ev}
    {xs : LinkCrossed} (ran : CallRan (effectiveConfig c₀ cs) h xs (advancedLink s now) q1 s' es q')
    (body : LinkConfigRelBody c₀ s l h cs) (start : CallStart (effectiveConfig c₀ cs) s cs.state (advancedLink s now).now q1 es1)
    (cap : ResolutionCapacity s') (uncalled : ∀ x ∈ xs, ∀ asked, x ≠ .above (.call asked) := by simp)
    (plain : NoFrame xs ∨ ∀ e ∈ es, PlainFrame e := by exact .inl (by simp [NoFrame])) :
    ∃ all last, FinishLinkConfigPost c₀ s s' l cs now h xs q' (es1 ++ es) all last ∧
      ∀ e ∈ all.map LinkConfigEv.normal, ¬ e.IsSetting := by
  obtain ⟨all, last, done⟩ := finish_linkConfigCall body start (advancedLink_clock s now) ran.runs ran.below ran.above
    ran.up ran.down ran.times ran.inv ran.solicit_at cap ran.clean ran.undeferred plain
  exact ⟨all, last, done, linkConfigKept_logs_no_setting (linkKept_core body.kept) (linkKept_core done.body.kept)
    (by simp) uncalled⟩

/-- `emit` of the frame planned. -/
theorem linkConfig_emit_keeps (rel : LinkConfigRel c₀ s l h) (held : min now.val (U64.max - 1) ≤ s.now.val)
    (plan : PlanAt AlmostRest s hd) (out : Slice U8) (size : out.length = hd.len.val) :
    ∃ s' out' es, lm.layer.emit s now out = ok (s', out') ∧ out'.length = hd.len.val ∧
      LinkConfigRel c₀ s' (l ++ es) (h ++ [.down (.unit hd.requested out'.val)]) ∧
      (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) es ∧
      Machines.Calls.OnTime (linkConfigRfc c₀) l es ((linkConfigRfc c₀).clock l now) ((linkConfigRfc c₀).clock l now) ∧
      ∀ e ∈ es, ¬ e.IsSetting := by
  obtain ⟨cs, body⟩ := rel
  obtain ⟨q1, _, start⟩ := call_start body.inv le_rfl
  obtain ⟨s', out', _, _, went, -⟩ := plan_emits start.inv body.solicit_at held plan size
  have ran := went.ran (h := h) hd.requested
  rw [← advancedLink_at held] at ran
  rw [← congrArg Link.now (advancedLink_at held)] at start
  obtain ⟨_, _, done, ordinary⟩ := finish_linkConfigRan ran body start
    (LinkLayerResCap.emit_preserves_resolution_capacity body.cap_fresh.1 went.run) (plain := .inr went.plain)
  exact ⟨s', out', _, went.run, went.out_len.trans size, done.rel, done.at_time, done.on_time, ordinary⟩

/-- `unsent` of the frame planned. -/
theorem linkConfig_unsent_keeps (rel : LinkConfigRel c₀ s l h) (held : min now.val (U64.max - 1) ≤ s.now.val)
    (plan : PlanAt AlmostRest s hd) (f : fictionet_interface_datagrams.SendRefusal) :
    ∃ s' es, lm.layer.unsent s now f = ok s' ∧
      LinkConfigRel c₀ s' (l ++ es) (h ++ [.down (.request hd.requested), .unsent f]) ∧
      (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) es ∧
      Machines.Calls.OnTime (linkConfigRfc c₀) l es ((linkConfigRfc c₀).clock l now) ((linkConfigRfc c₀).clock l now) ∧
      ∀ e ∈ es, ¬ e.IsSetting := by
  obtain ⟨cs, body⟩ := rel
  obtain ⟨q1, _, start⟩ := call_start body.inv le_rfl
  obtain ⟨s', _, _, went⟩ := plan_unsent start.inv body.solicit_at body.cap_fresh.1 held plan f
  have ran := went.ran (h := h) hd.requested
  rw [← advancedLink_at held] at ran
  rw [← congrArg Link.now (advancedLink_at held)] at start
  obtain ⟨_, _, done, ordinary⟩ := finish_linkConfigRan ran body start
    (LinkLayerWakeProgress.unsent_preserves_resolution_capacity body.inv body.cap_fresh.1 went.run)
  exact ⟨s', _, went.run, done.rel, done.at_time, done.on_time, ordinary⟩

end Planned

private theorem LinkConfigRel.output_arp_record {c₀ : _root_.Link.Calls.Config}
    {before after : lm.State}
    {start events : List LinkConfigEv} {crossed tail : LinkCrossed}
    (prior : LinkConfigRel c₀ before start crossed)
    (returned : LinkConfigRel c₀ after (start ++ events) (crossed ++ tail))
    (normal : ∀ ev ∈ events, ∃ ordinary, ev = .normal ordinary)
    (noFrame : ∀ frame, .below frame ∉ tail)
    (rows : ArpOutputRecord before after) (within : after.now.val < U64.max)
    (record : LinkArpRecord c₀ before start) : LinkArpRecord c₀ after (start ++ events) := by
  obtain ⟨cs, here⟩ := prior
  obtain ⟨next, there⟩ := returned
  have kept := here.kept
  have keptAfter := there.kept
  rw [linkReading_eq_core] at kept keptAfter
  refine arp_record_of_no_frame kept keptAfter normal noFrame ?_ ?_ record
  · intro old out oldRun outRun entry member earlier held
    rw [(linkConfigRuns_agree oldRun here.runs).2.arp_eq] at earlier
    rw [(linkConfigRuns_agree outRun there.runs).2.arp_eq] at member
    have fresh := there.cap_fresh.2 entry member
    have bound : after.now.val < entry.2.merged + before.keep_ms.val := by
      rw [← here.inv.station_timeout, ← there.inv.clock_eq]
      exact fresh
    exact rows.pairs after.now entry (here.inv.arp_entry_held_at earlier held bound within)
  · intro prior out _ outRun asked known row member at_ stamp
    rcases rows.requests prior.state known row member at_ stamp with earlier | newStamp
    · exact asked earlier
    · rw [(linkConfigRuns_agree outRun there.runs).2.arp_eq]
      exact arp_record_of_pending_attempt there.runs there.inv rfl member newStamp.1 newStamp.2 stamp

/-- A native Link output keeps its ARP pairs, and the request stamp it
actually writes has the same address and time in the selected log. -/
theorem LinkConfigRel.emit_arp_record {c₀ : _root_.Link.Calls.Config}
    {before after : lm.State} {now : U64} {buffer wire : Slice U8}
    {start events : List LinkConfigEv} {crossed : LinkCrossed}
    (prior : LinkConfigRel c₀ before start crossed)
    (returned : LinkConfigRel c₀ after (start ++ events)
      (crossed ++ [.down (.unit () wire.val)]))
    (normal : ∀ ev ∈ events, ∃ ordinary, ev = .normal ordinary)
    (ran : lm.layer.emit before now buffer = ok (after, wire)) (within : after.now.val < U64.max)
    (record : LinkArpRecord c₀ before start) : LinkArpRecord c₀ after (start ++ events) :=
  prior.output_arp_record returned normal (by simp) (emit_arp_rows ran).to_record within record

/-- Wrapping an actual transport frame retains the ARP record of the selected output run. -/
theorem LinkConfigRel.wrap_arp_record {c₀ : _root_.Link.Calls.Config}
    {before after : lm.State} {now : U64} {buffer wire : Slice U8}
    {request : fictionet_interface_packets.Frame U32} {body padded : List U8}
    {start events : List LinkConfigEv} {crossed : LinkCrossed}
    (prior : LinkConfigRel c₀ before start crossed)
    (returned : LinkConfigRel c₀ after (start ++ events)
      (crossed ++ [.above (.unit request body), .down (.unit () padded)]))
    (normal : ∀ ev ∈ events, ∃ ordinary, ev = .normal ordinary)
    (ran : lm.layer.wrap before now request buffer = ok (after, wire)) (within : after.now.val < U64.max)
    (record : LinkArpRecord c₀ before start) : LinkArpRecord c₀ after (start ++ events) :=
  prior.output_arp_record returned normal (by simp) (wrap_arp_rows ran).to_record within record

/-- Discarding a prepared Ethernet frame preserves the record on the actual
unsent suffix, including any internal request attempt. -/
theorem LinkConfigRel.unsent_arp_record {c₀ : _root_.Link.Calls.Config}
    {before after : lm.State} {now : U64} {why : fictionet_interface_datagrams.SendRefusal}
    {start events : List LinkConfigEv} {crossed tail : LinkCrossed}
    (prior : LinkConfigRel c₀ before start crossed)
    (returned : LinkConfigRel c₀ after (start ++ events) (crossed ++ tail))
    (normal : ∀ ev ∈ events, ∃ ordinary, ev = .normal ordinary)
    (noFrame : ∀ frame, .below frame ∉ tail)
    (ran : lm.layer.unsent before now why = ok after) (within : after.now.val < U64.max)
    (record : LinkArpRecord c₀ before start) : LinkArpRecord c₀ after (start ++ events) :=
  prior.output_arp_record returned normal noFrame (LinkLayerArp.unsent_arp_record ran) within record

/-- Deferral can move Link's clock without writing any ARP row. -/
theorem LinkConfigRel.deferred_arp_record {c₀ : _root_.Link.Calls.Config}
    {before after : lm.State} {now : U64}
    {start events : List LinkConfigEv} {crossed tail : LinkCrossed}
    (prior : LinkConfigRel c₀ before start crossed)
    (returned : LinkConfigRel c₀ after (start ++ events) (crossed ++ tail))
    (normal : ∀ ev ∈ events, ∃ ordinary, ev = .normal ordinary)
    (noFrame : ∀ frame, .below frame ∉ tail)
    (ran : lm.layer.deferred before now = ok after) (within : after.now.val < U64.max)
    (record : LinkArpRecord c₀ before start) : LinkArpRecord c₀ after (start ++ events) := by
  obtain rfl := Library.ok_inj ((LinkEffect.deferred_eq lm.mem before now).symm.trans ran)
  have rows : (LinkEffect.markDeferred (LinkEffect.advancedLink before now)).neighbours = before.neighbours := rfl
  exact prior.output_arp_record returned normal noFrame (ArpOutputRows.of_rows rows).to_record within record

/-- The upper call keeps the rows, interpreted at the clock of its returned history. -/
theorem LinkConfigRel.call_arp_record {c₀ : _root_.Link.Calls.Config}
    {before after : lm.State} {now : U64}
    {request : fictionet_interface_packets.LinkCall} {answer : fictionet_interface_packets.LinkAnswer}
    {start events : List LinkConfigEv} {crossed : LinkCrossed}
    (prior : LinkConfigRel c₀ before start crossed)
    (returned : LinkConfigRel c₀ after (start ++ events) (crossed ++ [.above (.call request), .up (.answer answer)]))
    (normal : ∀ ev ∈ events, ∃ ordinary, ev = .normal ordinary)
    (ran : Link.call lm.mem before now request = ok (answer, after)) (within : after.now.val < U64.max)
    (record : LinkArpRecord c₀ before start) : LinkArpRecord c₀ after (start ++ events) :=
  prior.output_arp_record returned normal (by simp) (ArpOutputRows.of_rows (call_keeps_arp_rows ran)).to_record within record

end LinkLayerForm
