import LinkLayer.Effect.Entry
import LinkLayer.Top.Deps.Wrap
import LinkLayer.Top.Form.PacketsUp
import LinkLayer.Top.Form.EventSetting
import LinkLayer.Top.Form.DisabledV6.Arrive
import LinkLayer.Top.Form.FirstSolicit

/-! # `prepare` on Ethernet under MTU 1280

A request or a reply of ARP goes out, or nothing. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open Machines Machines.Calls
open LinkLayerState LinkLayerArp LinkLayerTop LinkLayerDisabledV6Eth

set_option autoImplicit false

namespace LinkLayerForm

variable {lm : _root_.Link.Calls.LinkMemory}

/-- `MeetsRfc.prepare` postcondition shape for `DisabledV6EthConfigRel c₀`. -/
abbrev DisabledV6EthConfigPreparePost (c₀ : _root_.Link.Calls.Config)
    (s : lm.State) (l : List LinkConfigEv) (h : LinkCrossed) (now : U64) : Prop :=
  ∃ o s' es, lm.layer.prepare s now = ok (o, s') ∧
    DisabledV6EthConfigRel c₀ s' (l ++ es) h ∧
    (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) es ∧
    (∀ hd, o = some hd → hd.len.val ≤ max 60 (14 + c₀.station.deviceMtu) ∧
      hd.len.val ≤ max 60 (14 + c₀.station.deviceMtu) ∧
      Machines.Calls.OnTime (linkConfigRfc c₀) l es
        ((linkConfigRfc c₀).clock l now) ((linkConfigRfc c₀).clock l now) ∧
      (∀ out : Slice U8, out.length = hd.len.val →
        ∃ s'' out' es', lm.layer.emit s' now out = ok (s'', out') ∧
          out'.length = hd.len.val ∧
          DisabledV6EthConfigRel c₀ s'' (l ++ es ++ es') (h ++ [.down (.unit hd.requested out'.val)]) ∧
          (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock (l ++ es) now) es' ∧
          Machines.Calls.OnTime (linkConfigRfc c₀) (l ++ es) es'
            ((linkConfigRfc c₀).clock (l ++ es) now) ((linkConfigRfc c₀).clock (l ++ es) now) ∧
          ∀ e ∈ es', ¬ e.IsSetting) ∧
      (∀ f : fictionet_interface_datagrams.SendRefusal,
        ∃ s'' es', lm.layer.unsent s' now f = ok s'' ∧
          DisabledV6EthConfigRel c₀ s'' (l ++ es ++ es') (h ++ [.down (.request hd.requested), .unsent f]) ∧
          (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock (l ++ es) now) es' ∧
          Machines.Calls.OnTime (linkConfigRfc c₀) (l ++ es) es'
            ((linkConfigRfc c₀).clock (l ++ es) now) ((linkConfigRfc c₀).clock (l ++ es) now) ∧
          ∀ e ∈ es', ¬ e.IsSetting) ∧
      (∃ s'' es', lm.layer.deferred s' now = ok s'' ∧
        Machines.Calls.DeferredThen (linkConfigRfc c₀) _root_.Link.Calls.linkReading
          (DisabledV6EthConfigRel c₀) s'' (l ++ es) es' h hd.requested now ∧
        (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock (l ++ es) now) es' ∧
        Machines.Calls.OnTime (linkConfigRfc c₀) (l ++ es) es'
          ((linkConfigRfc c₀).clock (l ++ es) now) ((linkConfigRfc c₀).clock (l ++ es) now) ∧
        ∀ e ∈ es', ¬ e.IsSetting)) ∧
    (o = none →
      Machines.Calls.OnTime (linkConfigRfc c₀) l es
        ((linkConfigRfc c₀).clock l now + 1) ((linkConfigRfc c₀).clock l now) ∧
      ((∃ s'', lm.takes.pull s' now = ok (.Nothing, s'')) →
        (∀ w : U64, lm.layer.wake s' = ok w → (linkConfigRfc c₀).clock l now < w.val →
          ¬ (linkConfigRfc c₀).Due (l ++ es) ((linkConfigRfc c₀).clock l now)) ∧
        ∀ w : U64, lm.layer.wake s' = ok w → w.val = U64.max →
          (linkConfigRfc c₀).Recoverable (l ++ es) ((linkConfigRfc c₀).latest (l ++ es)) →
          (linkConfigRfc c₀).Finished (l ++ es))) ∧
    ∀ e ∈ es, ¬ e.IsSetting

/-- What a call did, added to the log and the history. -/
private theorem _root_.LinkLayerDisabledV6Eth.DisabledRan.extends {c₀ : _root_.Link.Calls.Config} {s t : lm.State}
    {l : List LinkConfigEv} {h xs : LinkCrossed} {cs : LinkConfigState} {clock : Nat} {below down es r}
    (ran : DisabledRan (effectiveConfig c₀ cs) clock cs.state below down t es r) (body : DisabledV6EthConfigRelBody c₀ s l h cs)
    (tookBelow : below = Machines.Calls.tookBelow _root_.Link.Calls.linkReading h xs)
    (tookAbove : [] = Machines.Calls.tookAbove _root_.Link.Calls.linkReading h xs) (ups : Machines.Calls.ups xs = [])
    (downs : List.Forall₂ _root_.Link.Calls.linkReading.down (Machines.Calls.downs xs) down)
    (plain : NoFrame xs ∨ ∀ e ∈ es, PlainFrame e := by exact .inl (by simp [NoFrame])) :
    DisabledV6EthConfigRelBody c₀ t (l ++ es.map LinkConfigEv.normal) (h ++ xs) { cs with state := r } ∧
      (linkConfigRfc c₀).At clock (es.map LinkConfigEv.normal) :=
  ⟨body.extend_normal ran.runs (ran.below.trans tookBelow) (ran.above.trans tookAbove)
      (by rw [ran.up, ups]; exact .nil) (ran.down ▸ downs) ran.inv plain,
    disabledV6EthConfig_at_map_normal fun e there at_ is => by
      have is : (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).time e = some at_ := is
      rcases ran.times e there with none_ | some_
      · rw [none_] at is; cases is
      · rw [some_] at is; exact (Option.some.inj is).symm⟩

/-- `MeetsRfc.prepare` for `DisabledV6EthConfigRel c₀`. -/
theorem disabledV6EthConfigRel_prepare {c₀ : _root_.Link.Calls.Config}
    {s : lm.State} {l : List LinkConfigEv} {h : LinkCrossed} (now : U64)
    (hrel : DisabledV6EthConfigRel c₀ s l h) :
    DisabledV6EthConfigPreparePost c₀ s l h now := by
  obtain ⟨cs, body⟩ := hrel
  obtain ⟨header, t, es, r, run, ran, clock, plan⟩ := body.inv.prepares now
  have held : min now.val (U64.max - 1) ≤ t.now.val := by rw [clock, advancedLink_clock]; exact le_max_right _ _
  obtain ⟨body1, at1⟩ := ran.extends (xs := []) body rfl rfl rfl .nil
  rw [List.append_nil] at body1
  have next : (linkConfigRfc c₀).clock (l ++ es.map LinkConfigEv.normal) now = t.now.val := by
    rw [disabledV6EthConfig_clock_eq_max body1.runs body1.inv, Nat.max_eq_left held]
  have normal (es : List _root_.Link.Calls.Ev) : ∀ e ∈ es.map LinkConfigEv.normal, ∃ ev, e = LinkConfigEv.normal ev :=
    fun _ there => (List.mem_map.mp there).imp fun _ is => is.2.symm
  refine ⟨header, t, _, run, ⟨_, body1⟩, ?_, fun hd offered => ?_, fun _ => ⟨disabledV6EthConfig_onTime body1.runs body1.inv _ _,
    fun _ => ⟨fun _ _ _ => linkConfig_not_due_without_ipv6 body1.runs body1.inv,
      fun w wakes never _ => ⟨_, body1.runs, ran.inv.done wakes never⟩⟩⟩,
    linkConfigKept_quiet_no_setting body.kept body1.kept (normal es)⟩
  · rwa [disabledV6EthConfig_clock_eq_max body.runs body.inv, ← advancedLink_clock]
  · have plan := plan hd offered
    have short : hd.len.val ≤ max 60 (14 + c₀.station.deviceMtu) := by rw [ran.inv.plan_sixty plan]; exact le_max_left _ _
    rw [next]
    refine ⟨short, short, disabledV6EthConfig_onTime body1.runs body1.inv _ _, fun out size => ?_, fun f => ?_,
      next ▸ disabledV6EthConfigRel_deferred _ held ⟨_, body1⟩⟩
    · obtain ⟨t', out', es', r', run', sixty, ran'⟩ := ran.inv.emits held plan size
      obtain ⟨body2, at2⟩ := ran'.extends (xs := [.down (.unit hd.requested out'.val)]) body1
        (by simp [Machines.Calls.tookBelow]) (by simp [Machines.Calls.tookAbove]) (by simp [Machines.Calls.ups])
        (by simp [Machines.Calls.downs, _root_.Link.Calls.linkReading])
        (.inr (plainFrame_of_short ran'.runs ran'.below (by rw [ran'.down]; simp [sixty.le])))
      exact ⟨t', out', _, run', sixty.trans (ran.inv.plan_sixty plan).symm, ⟨_, body2⟩, at2,
        disabledV6EthConfig_onTime body2.runs body2.inv _ _,
        linkConfigKept_logs_no_setting body1.kept body2.kept (normal es') (by simp)⟩
    · obtain ⟨t', es', r', run', ran'⟩ := ran.inv.unsents held plan f
      obtain ⟨body2, at2⟩ := ran'.extends (xs := [.down (.request hd.requested), .unsent f]) body1
        (by simp [Machines.Calls.tookBelow, _root_.Link.Calls.linkReading]; cases f <;> rfl) (by simp [Machines.Calls.tookAbove])
        (by simp [Machines.Calls.ups]) (by simp [Machines.Calls.downs, _root_.Link.Calls.linkReading])
      exact ⟨t', _, run', ⟨_, body2⟩, at2, disabledV6EthConfig_onTime body2.runs body2.inv _ _,
        linkConfigKept_logs_no_setting body1.kept body2.kept (normal es') (by simp)⟩

/-- The exact prepared Link and chosen log keep the reached ARP record. -/
theorem DisabledV6EthConfigRel.prepare_arp_record {c₀ : _root_.Link.Calls.Config}
    {before after : lm.State} {now : U64} {offer : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
    {start events : List LinkConfigEv} {crossed : LinkCrossed}
    (prior : DisabledV6EthConfigRel c₀ before start crossed)
    (returned : DisabledV6EthConfigRel c₀ after (start ++ events) crossed)
    (normal : ∀ ev ∈ events, ∃ ordinary, ev = .normal ordinary)
    (ran : lm.layer.prepare before now = ok (offer, after)) (within : after.now.val < U64.max)
    (record : LinkArpRecord c₀ before start) : LinkArpRecord c₀ after (start ++ events) := by
  obtain ⟨cs, here⟩ := prior
  obtain ⟨next, there⟩ := returned
  refine arp_record_of_no_frame (tail := []) here.kept (by simpa only [List.append_nil] using there.kept)
    normal (by simp) ?_ ?_ record
  · intro old out oldRun outRun entry member earlier held
    rw [(linkConfigRuns_agree oldRun here.runs).2.arp_eq] at earlier
    rw [(linkConfigRuns_agree outRun there.runs).2.arp_eq] at member
    have fresh := there.inv.fresh entry member
    have bound : after.now.val < entry.2.merged + before.keep_ms.val := by
      change (shadowLink after).now.val < entry.2.merged + (shadowLink before).keep_ms.val
      rw [← here.inv.shadow.station_timeout, ← there.inv.shadow.clock_eq]
      exact fresh
    exact (prepare_keeps_arp_rows ran).1 _ entry
      (here.inv.shadow.arp_entry_held_at earlier held bound within)
  · intro old _ _ _ asked known row member at_ stamp
    exact asked ((prepare_keeps_arp_rows ran).2 _ known row member at_ stamp)

#print axioms DisabledV6EthConfigRel.prepare_arp_record

private theorem DisabledV6EthConfigRel.output_arp_record {c₀ : _root_.Link.Calls.Config}
    {before after : lm.State}
    {start events : List LinkConfigEv} {crossed tail : LinkCrossed}
    (prior : DisabledV6EthConfigRel c₀ before start crossed)
    (returned : DisabledV6EthConfigRel c₀ after (start ++ events) (crossed ++ tail))
    (normal : ∀ ev ∈ events, ∃ ordinary, ev = .normal ordinary)
    (noFrame : ∀ frame, .below frame ∉ tail)
    (rows : ArpOutputRecord before after) (within : after.now.val < U64.max)
    (record : LinkArpRecord c₀ before start) : LinkArpRecord c₀ after (start ++ events) := by
  obtain ⟨cs, here⟩ := prior
  obtain ⟨next, there⟩ := returned
  have kept := here.kept
  have keptAfter := there.kept
  refine arp_record_of_no_frame kept keptAfter normal noFrame ?_ ?_ record
  · intro old out oldRun outRun entry member earlier held
    rw [(linkConfigRuns_agree oldRun here.runs).2.arp_eq] at earlier
    rw [(linkConfigRuns_agree outRun there.runs).2.arp_eq] at member
    have fresh := there.inv.fresh entry member
    have bound : after.now.val < entry.2.merged + before.keep_ms.val := by
      change (shadowLink after).now.val < entry.2.merged + (shadowLink before).keep_ms.val
      rw [← here.inv.shadow.station_timeout, ← there.inv.shadow.clock_eq]
      exact fresh
    exact rows.pairs after.now entry (here.inv.shadow.arp_entry_held_at earlier held bound within)
  · intro prior out _ outRun asked known row member at_ stamp
    rcases rows.requests prior.state known row member at_ stamp with earlier | newStamp
    · exact asked earlier
    · rw [(linkConfigRuns_agree outRun there.runs).2.arp_eq]
      exact arp_record_of_pending_attempt there.runs there.inv.shadow rfl member newStamp.1 newStamp.2 stamp

/-- A native Link output keeps its ARP pairs, and the request stamp it
actually writes has the same address and time in the selected log. -/
theorem DisabledV6EthConfigRel.emit_arp_record {c₀ : _root_.Link.Calls.Config}
    {before after : lm.State} {now : U64} {buffer wire : Slice U8}
    {start events : List LinkConfigEv} {crossed : LinkCrossed}
    (prior : DisabledV6EthConfigRel c₀ before start crossed)
    (returned : DisabledV6EthConfigRel c₀ after (start ++ events)
      (crossed ++ [.down (.unit () wire.val)]))
    (normal : ∀ ev ∈ events, ∃ ordinary, ev = .normal ordinary)
    (ran : lm.layer.emit before now buffer = ok (after, wire)) (within : after.now.val < U64.max)
    (record : LinkArpRecord c₀ before start) : LinkArpRecord c₀ after (start ++ events) :=
  prior.output_arp_record returned normal (by simp) (emit_arp_rows ran).to_record within record

/-- Wrapping an actual transport frame retains the ARP record of the selected output run. -/
theorem DisabledV6EthConfigRel.wrap_arp_record {c₀ : _root_.Link.Calls.Config}
    {before after : lm.State} {now : U64} {buffer wire : Slice U8}
    {request : fictionet_interface_packets.Frame U32} {body padded : List U8}
    {start events : List LinkConfigEv} {crossed : LinkCrossed}
    (prior : DisabledV6EthConfigRel c₀ before start crossed)
    (returned : DisabledV6EthConfigRel c₀ after (start ++ events)
      (crossed ++ [.above (.unit request body), .down (.unit () padded)]))
    (normal : ∀ ev ∈ events, ∃ ordinary, ev = .normal ordinary)
    (ran : lm.layer.wrap before now request buffer = ok (after, wire)) (within : after.now.val < U64.max)
    (record : LinkArpRecord c₀ before start) : LinkArpRecord c₀ after (start ++ events) :=
  prior.output_arp_record returned normal (by simp) (wrap_arp_rows ran).to_record within record

/-- Discarding a prepared Ethernet frame preserves the record on the actual
unsent suffix, including any internal request attempt. -/
theorem DisabledV6EthConfigRel.unsent_arp_record {c₀ : _root_.Link.Calls.Config}
    {before after : lm.State} {now : U64} {why : fictionet_interface_datagrams.SendRefusal}
    {start events : List LinkConfigEv} {crossed tail : LinkCrossed}
    (prior : DisabledV6EthConfigRel c₀ before start crossed)
    (returned : DisabledV6EthConfigRel c₀ after (start ++ events) (crossed ++ tail))
    (normal : ∀ ev ∈ events, ∃ ordinary, ev = .normal ordinary)
    (noFrame : ∀ frame, .below frame ∉ tail)
    (ran : lm.layer.unsent before now why = ok after) (within : after.now.val < U64.max)
    (record : LinkArpRecord c₀ before start) : LinkArpRecord c₀ after (start ++ events) :=
  prior.output_arp_record returned normal noFrame (LinkLayerArp.unsent_arp_record ran) within record

/-- Deferral can move Link's clock without writing any ARP row. -/
theorem DisabledV6EthConfigRel.deferred_arp_record {c₀ : _root_.Link.Calls.Config}
    {before after : lm.State} {now : U64}
    {start events : List LinkConfigEv} {crossed tail : LinkCrossed}
    (prior : DisabledV6EthConfigRel c₀ before start crossed)
    (returned : DisabledV6EthConfigRel c₀ after (start ++ events) (crossed ++ tail))
    (normal : ∀ ev ∈ events, ∃ ordinary, ev = .normal ordinary)
    (noFrame : ∀ frame, .below frame ∉ tail)
    (ran : lm.layer.deferred before now = ok after) (within : after.now.val < U64.max)
    (record : LinkArpRecord c₀ before start) : LinkArpRecord c₀ after (start ++ events) := by
  obtain rfl := Library.ok_inj ((LinkEffect.deferred_eq lm.mem before now).symm.trans ran)
  have rows : (LinkEffect.markDeferred (LinkEffect.advancedLink before now)).neighbours = before.neighbours := rfl
  exact prior.output_arp_record returned normal noFrame (ArpOutputRows.of_rows rows).to_record within record

/-- The upper call keeps the rows, interpreted at the clock of its returned history. -/
theorem DisabledV6EthConfigRel.call_arp_record {c₀ : _root_.Link.Calls.Config}
    {before after : lm.State} {now : U64}
    {request : fictionet_interface_packets.LinkCall} {answer : fictionet_interface_packets.LinkAnswer}
    {start events : List LinkConfigEv} {crossed : LinkCrossed}
    (prior : DisabledV6EthConfigRel c₀ before start crossed)
    (returned : DisabledV6EthConfigRel c₀ after (start ++ events) (crossed ++ [.above (.call request), .up (.answer answer)]))
    (normal : ∀ ev ∈ events, ∃ ordinary, ev = .normal ordinary)
    (ran : Link.call lm.mem before now request = ok (answer, after)) (within : after.now.val < U64.max)
    (record : LinkArpRecord c₀ before start) : LinkArpRecord c₀ after (start ++ events) :=
  prior.output_arp_record returned normal (by simp) (ArpOutputRows.of_rows (call_keeps_arp_rows ran)).to_record within record

#print axioms DisabledV6EthConfigRel.call_arp_record
#print axioms DisabledV6EthConfigRel.deferred_arp_record
#print axioms DisabledV6EthConfigRel.unsent_arp_record
#print axioms DisabledV6EthConfigRel.emit_arp_record
#print axioms DisabledV6EthConfigRel.wrap_arp_record

end LinkLayerForm
