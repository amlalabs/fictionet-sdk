import LayerOnTime
import LinkLayer.Top.Form.DisabledV6.Clock
import LinkLayer.Top.Form.DisabledV6.Pull
import LinkLayer.Top.Form.Ethernet.Clock
import LinkLayer.Top.Form.Ethernet.Meets
import LinkLayer.Top.WakeClock

/-! # Link's wake while its clock is behind the log's time

When Link's own clock trails the time `t` of its log, its wake as it stands comes before every
deadline of that log. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open Machines Machines.Calls
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerForm

variable {lm : _root_.Link.Calls.LinkMemory}

/-- While a link's clock is behind `t` (with `t < U64.max` and `r.latest l = t`), if the link
moved to `t` wakes before every deadline of `l`, then the link as it stands does too. -/
theorem link_behind_wake_before {M A N O N6 R6 D6 Ow OU : Type _}
    {E Bl Up Ab Dn : Type} {r : Machines.Rfc E Bl Up Ab Dn}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    {s : Link M A N O N6 R6 D6 Ow OU} {t w' : U64} {l : List E}
    (before : s.now.val < t.val) (small : t.val < U64.max) (latest : r.latest l = t.val)
    (atTarget : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake mem
      { s with now := t } = ok w')
    (bound : WakeBefore r l w') :
    ∃ w, Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake mem s = ok w ∧
      WakeBefore r l w := by
  obtain ⟨w, other, run, otherRun, near⟩ := LinkLayerTop.wake_behind mem s before
  cases Library.ok_inj (otherRun.symm.trans atTarget)
  refine ⟨w, run, ?_⟩
  rcases near with earlier | passed
  · exact bound.le earlier
  · intro can t' cannot
    have late : t.val < t' := Nat.lt_of_not_le fun early => cannot (can.mono (by omega))
    exact ⟨by omega, by omega⟩

/-- The log's latest time under a staged IPv6-capable Ethernet relation is its target clock. -/
theorem LinkClockRel.latest_eq {c₀ : _root_.Link.Calls.Config}
    {s : lm.State} {t : U64} {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : LinkClockRel c₀ s t l h) : (linkConfigRfc c₀).latest l = t.val := by
  obtain ⟨_, body⟩ := rel
  exact linkConfigRuns_latest body.at_target.runs body.at_target.inv

/-- The log's latest time under a staged IPv6-disabled Ethernet relation is its target clock. -/
theorem DisabledV6EthClockRel.latest_eq {c₀ : _root_.Link.Calls.Config}
    {s : lm.State} {t : U64} {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : DisabledV6EthClockRel c₀ s t l h) : (linkConfigRfc c₀).latest l = t.val := by
  obtain ⟨_, _, _, _, _, _, _, _, latest, _⟩ := disabledV6EthConfigRel_readback rel.at_target
  exact latest.symm

/-- A staged IPv6-capable Ethernet link's wake comes before every deadline of its log. -/
theorem LinkClockRel.wake_before {c₀ : _root_.Link.Calls.Config}
    {s : lm.State} {t : U64} {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : LinkClockRel c₀ s t l h) (small : t.val < U64.max) :
    ∃ w, Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake lm.mem s = ok w ∧
      WakeBefore (linkConfigRfc c₀) l w := by
  by_cases same : s.now = t
  · exact linkConfigRel_wake_spec (rel.to_linkConfigRel same)
  · obtain ⟨cs, body⟩ := rel
    have before : s.now.val < t.val :=
      Nat.lt_of_le_of_ne body.clock_le fun eq => same (UScalar.eq_of_val_eq eq)
    have latest : (linkConfigRfc c₀).latest l = t.val :=
      linkConfigRuns_latest body.at_target.runs body.at_target.inv
    obtain ⟨w', atTarget, bound⟩ := linkConfigRel_wake_spec ⟨cs, body.at_target⟩
    exact link_behind_wake_before lm.mem before small latest atTarget bound

/-- A staged IPv6-disabled Ethernet link's wake comes before every deadline of its log. -/
theorem DisabledV6EthClockRel.wake_before {c₀ : _root_.Link.Calls.Config}
    {s : lm.State} {t : U64} {l : List LinkConfigEv} {h : LinkCrossed}
    (rel : DisabledV6EthClockRel c₀ s t l h) :
    ∃ w, Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake lm.mem s = ok w ∧
      WakeBefore (linkConfigRfc c₀) l w := by
  obtain ⟨w, run, _⟩ := LinkEffect.wake_effect lm.mem s
  obtain ⟨_, body⟩ := rel.at_target
  exact ⟨w, run, fun _ t' hnot =>
    absurd ((disabledV6EthConfig_finishes body.inv t').recoverable body.runs) hnot⟩

#print axioms link_behind_wake_before
#print axioms LinkClockRel.latest_eq
#print axioms DisabledV6EthClockRel.latest_eq
#print axioms LinkClockRel.wake_before
#print axioms DisabledV6EthClockRel.wake_before

end LinkLayerForm
