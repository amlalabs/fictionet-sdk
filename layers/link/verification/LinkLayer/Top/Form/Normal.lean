import LinkLayer.Inv.State.Ring
import LinkLayer.Top.Deps.Macros
import LinkLayer.Top.Form.Rule

/-! # The events of `Link.Calls.rfc` as events of the form -/

open Aeneas Aeneas.Std Result
open LinkLayerState LinkLayerTop LinkDriven

set_option autoImplicit false

namespace LinkLayerForm

/-- Link-to-IP boundary event history type matching `LinkLayerTop.TopRel`. -/
abbrev LinkCrossed :=
  List (Machines.Calls.Ev (fictionet_interface_frames.Wire (Slice U8))
    (fictionet_interface_packets.ToIp (Slice U8))
    (fictionet_interface_packets.Frame U32)
    fictionet_interface_packets.Taken
    fictionet_interface_frames.Device
    fictionet_interface_frames.Device
    fictionet_interface_packets.LinkCall
    fictionet_interface_packets.LinkAnswer
    fictionet_interface_datagrams.SendRefusal)

theorem linkConfigRuns_of_normal {c₀ : _root_.Link.Calls.Config}
    {l : List _root_.Link.Calls.Ev} {q : _root_.Link.Calls.State}
    (hrun : Machines.Rfc.Runs (fun x => x = _root_.Link.Calls.State.initial c₀)
      (_root_.Link.Calls.Step c₀) l q) :
    Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀)
      (l.map LinkConfigEv.normal) ⟨c₀.station.ipv4Broadcasts, .ofConfig c₀, q⟩ := by
  induction hrun with
  | nil h0 => subst h0; exact .nil rfl
  | snoc _ hstep ih =>
    rw [List.map_append, List.map_singleton]
    exact .snoc ih ⟨by simpa [effectiveConfig, withBroadcasts_self] using hstep, rfl, rfl⟩

theorem linkConfigRuns_append_normal {c₀ : _root_.Link.Calls.Config}
    {l : List LinkConfigEv} {es : List _root_.Link.Calls.Ev}
    {cs : LinkConfigState} {q' : _root_.Link.Calls.State}
    (hrun : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs)
    (hes : Machines.Rfc.Runs (fun x => x = cs.state)
      (_root_.Link.Calls.Step (effectiveConfig c₀ cs)) es q') :
    Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀)
      (l ++ es.map LinkConfigEv.normal) { cs with state := q' } := by
  induction hes with
  | nil h0 => subst h0; simpa using hrun
  | snoc _ hstep ih =>
    rw [List.map_append, List.map_singleton, ← List.append_assoc]
    exact .snoc ih ⟨hstep, rfl, rfl⟩

theorem linkConfigKept_of_normal {c₀ : _root_.Link.Calls.Config}
    {l : List _root_.Link.Calls.Ev} {h : LinkCrossed}
    (hkept : Machines.Calls.Kept (_root_.Link.Calls.rfc c₀) linkReading l h) :
    Machines.Calls.Kept (linkConfigRfc c₀) linkReading (l.map LinkConfigEv.normal) h := by
  obtain ⟨q, hrun⟩ := hkept.allowed
  refine
    { allowed := ⟨⟨c₀.station.ipv4Broadcasts, .ofConfig c₀, q⟩, linkConfigRuns_of_normal hrun⟩
      below := by simpa [linkConfigRfc, Machines.Rfc.ofSteps, List.flatMap_map] using hkept.below
      above := by simpa [linkConfigRfc, Machines.Rfc.ofSteps, List.flatMap_map] using hkept.above
      up := by simpa [linkConfigRfc, Machines.Rfc.ofSteps, Machines.Rfc.madeUp, List.flatMap_map] using hkept.up
      down := by simpa [linkConfigRfc, Machines.Rfc.ofSteps, Machines.Rfc.madeDown, List.flatMap_map] using hkept.down }

theorem linkConfigKept_extend_normal {c₀ : _root_.Link.Calls.Config}
    {l : List LinkConfigEv} {es : List _root_.Link.Calls.Ev}
    {cs : LinkConfigState} {q' : _root_.Link.Calls.State}
    {h xs : LinkCrossed}
    (hrun : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs)
    (hes : Machines.Rfc.Runs (fun x => x = cs.state)
      (_root_.Link.Calls.Step (effectiveConfig c₀ cs)) es q')
    (hkept : Machines.Calls.Kept (linkConfigRfc c₀) linkReading l h)
    (hb : es.flatMap (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).below =
      Machines.Calls.tookBelow linkReading h xs)
    (ha : es.flatMap (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).above =
      Machines.Calls.tookAbove linkReading h xs)
    (hu : List.Forall₂ linkReading.up (Machines.Calls.ups xs)
      (es.flatMap (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).up))
    (hd : List.Forall₂ linkReading.down (Machines.Calls.downs xs)
      (es.flatMap (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).down)) :
    Machines.Calls.Kept (linkConfigRfc c₀) linkReading
      (l ++ es.map LinkConfigEv.normal) (h ++ xs) := by
  have hb' : (es.map LinkConfigEv.normal).flatMap (linkConfigRfc c₀).below =
      Machines.Calls.tookBelow linkReading h xs := by
    simpa [linkConfigRfc, Machines.Rfc.ofSteps, _root_.Link.Calls.rfc, List.flatMap_map] using hb
  have ha' : (es.map LinkConfigEv.normal).flatMap (linkConfigRfc c₀).above =
      Machines.Calls.tookAbove linkReading h xs := by
    simpa [linkConfigRfc, Machines.Rfc.ofSteps, _root_.Link.Calls.rfc, List.flatMap_map] using ha
  have hu' : List.Forall₂ linkReading.up (Machines.Calls.ups xs)
      ((es.map LinkConfigEv.normal).flatMap (linkConfigRfc c₀).up) := by
    simpa [linkConfigRfc, Machines.Rfc.ofSteps, _root_.Link.Calls.rfc, List.flatMap_map] using hu
  have hd' : List.Forall₂ linkReading.down (Machines.Calls.downs xs)
      ((es.map LinkConfigEv.normal).flatMap (linkConfigRfc c₀).down) := by
    simpa [linkConfigRfc, Machines.Rfc.ofSteps, _root_.Link.Calls.rfc, List.flatMap_map] using hd
  refine
    { allowed := ⟨{ cs with state := q' }, linkConfigRuns_append_normal hrun hes⟩
      below := by rw [List.flatMap_append, Machines.Calls.tookBelow_append, List.nil_append, hkept.below, hb']
      above := by rw [List.flatMap_append, Machines.Calls.tookAbove_append, List.nil_append, hkept.above, ha']
      up := by
        simp only [Machines.Calls.ups, Machines.Rfc.madeUp, List.filterMap_append, List.flatMap_append]
        exact forall₂_append hkept.up hu'
      down := by
        simp only [Machines.Calls.downs, Machines.Rfc.madeDown, List.filterMap_append, List.flatMap_append]
        exact forall₂_append hkept.down hd' }

end LinkLayerForm
