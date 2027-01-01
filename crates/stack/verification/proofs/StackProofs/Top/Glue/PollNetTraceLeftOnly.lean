import StackProofs.Top.Glue.PollNetTraceStepQuietLink
import StackProofs.Lemmas.LeftOnly
import StackProofs.Lemmas.KeptBeside
import LinkLayer.Top.LeftRules

/-! # What Link leaves alone

For Link (`LinkLeftOnly`), `busy` is `LinkLeaves`: the places for answers are all taken, and the frame asks for one more.
Every call of Link except `arrive` leaves no frame alone; `arrive` on Ethernet leaves one only then, and on bare IP
never (`BareIpLogRel.nothing_to_prepare`, `BareIpLogRel.nothing_held_back`).
`PublicBase.leftNormalLinkPack` packages this into the Link bundle used inside a poll. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls
open StackHeadlineJoin
open LinkLayerForm
open LinkReceiveLimit (Unlimited)
open LinkLayerTop (arrive_keeps_receive_limit refused_keeps_receive_limit)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

/-- Link's `LeftOnly` clause: every frame Link left alone is a control frame that asked for an answer, left on Ethernet while
the places for answers were all taken. -/
abbrev LinkLeftOnly (medium : fictionet_layer_link.Medium) (cfg : _root_.Link.Calls.Config) (r : Rfc LinkConfigEv _root_.Link.Calls.Below _root_.Link.Calls.Up
    _root_.Link.Calls.Above _root_.Link.Calls.Down)
    (log : List LinkConfigEv) (events : List PollLinkEv) : Prop :=
  StackAccept.LeftOnly r _root_.Link.Calls.linkReading (fun l b => LinkLeaves cfg l b ∧ medium = .Ethernet) log events

/-- Normal-tail Link relation together with `LinkLeftOnly`. -/
abbrev LinkLeftNormalFrom (medium : fictionet_layer_link.Medium) (cfg : _root_.Link.Calls.Config) (r : Rfc LinkConfigEv _root_.Link.Calls.Below _root_.Link.Calls.Up
    _root_.Link.Calls.Above _root_.Link.Calls.Down)
    (Rel : lm.State → List LinkConfigEv → List PollLinkEv → Prop) (l₀ : List LinkConfigEv) :
    lm.State → List LinkConfigEv → List PollLinkEv → Prop :=
  fun s l h => LinkNormalFrom Rel l₀ s l h ∧ LinkLeftOnly medium cfg r l h

/-- Normal-tail `MeetsRfc` with `LinkLeftOnly` for every Link medium. -/
theorem configuredLinkRelForMedium_leftNormal_meets_rfc
    (cfg : _root_.Link.Calls.Config) (deviceMtu : U32) (hmtu : cfg.deviceMtu = deviceMtu.val)
    (medium : fictionet_layer_link.Medium) (l₀ : List LinkConfigEv) (ahead : Prop := False) :
    MeetsRfc lm.takes StackHeadlineJoin.linkApi (linkConfigRfc cfg)
      _root_.Link.Calls.linkReading (_root_.Link.Calls.linkMaxFrameFor deviceMtu)
      (fun _ _ => True) RfcFormIpReading.ipBack
      (LinkLeftNormalFrom medium cfg (linkConfigRfc cfg) (configuredLinkLogRelForMedium cfg deviceMtu medium ahead) l₀)
      _root_.Link.Calls.linkSized (_root_.Link.Calls.linkSizedDownFor deviceMtu) := by
  refine StackAccept.MeetsRfc.beside (configuredLinkRelForMedium_normal_meets_rfc cfg deviceMtu hmtu medium l₀ ahead)
    StackAccept.LeftOnly.grows ?_
  intro s l h now b rel
  have fits : b.bytes.length ≤ s.receive_limit.val := by
    have hmax : s.receive_limit = core.num.Usize.MAX := by
      cases medium with
      | Ip => exact rel.1.2
      | Ethernet =>
        by_cases h1280 : 1280 ≤ deviceMtu.val
        · simp [configuredLinkLogRelForMedium, h1280] at rel; exact rel.1.2
        · simp [configuredLinkLogRelForMedium, h1280] at rel; exact rel.1.2
    rw [hmax]
    exact LinkLayerTop.frame_fits_unlimited b
  cases medium with
  | Ip =>
    obtain ⟨⟨bare, lim⟩, tail⟩ := rel
    obtain ⟨a, s', ran, hands, taken⟩ := (bareIpLog_logsOwn cfg).arrive now b bare fits
    refine ⟨a, s', ran, hands, ?_⟩
    rcases taken with ⟨es, after, at_, on, ref, plain⟩ | ⟨_, owes, _⟩
    · refine .inl ⟨es, fun open_ => ⟨⟨after open_, (arrive_keeps_receive_limit ran).trans lim⟩,
        tail.append (linkEvents_normal_of_no_setting plain)⟩, at_, on, fun held => absurd (held ▸ ran) (LinkLayerTop.arrive_ne_held b), fun x up why back => ?_⟩
      obtain ⟨s'', es', refused, after', at', on', plain'⟩ := ref x up why back
      exact ⟨s'', es', refused, ⟨⟨after', (refused_keeps_receive_limit refused).trans ((arrive_keeps_receive_limit ran).trans lim)⟩,
        (tail.append (linkEvents_normal_of_no_setting plain)).append (linkEvents_normal_of_no_setting plain')⟩,
        at', on'⟩
    · rcases owes with owes | held
      · exact absurd owes (bare.nothing_to_prepare now)
      · exact absurd held (bare.nothing_held_back now)
  | Ethernet =>
    by_cases h1280 : 1280 ≤ deviceMtu.val
    · have hrel : configuredLinkLogRelForMedium (lm := lm) cfg deviceMtu .Ethernet ahead = Unlimited (LinkConfigRel cfg) := by
        simp [configuredLinkLogRelForMedium, h1280]
      simp only [hrel] at rel ⊢
      obtain ⟨⟨eth, lim⟩, tail⟩ := rel
      obtain ⟨a, s', ran, hands, taken⟩ := linkConfigRel_arrive_spec now b eth fits
      refine ⟨a, s', ran, hands, ?_⟩
      rcases taken with ⟨es, after, at_, on, _, ref, plain⟩ | ⟨done, owes, control, es, leaves, after, at_, on, plain⟩
      · refine .inl ⟨es, fun _ => ⟨⟨after, (arrive_keeps_receive_limit ran).trans lim⟩,
          tail.append (linkEvents_normal_of_no_setting plain)⟩, at_, on, fun held => absurd (held ▸ ran) (LinkLayerTop.arrive_ne_held b), fun x up why back => ?_⟩
        obtain ⟨s'', es', refused, after', at', on', plain'⟩ := ref x up why back
        exact ⟨s'', es', refused, ⟨⟨after', (refused_keeps_receive_limit refused).trans ((arrive_keeps_receive_limit ran).trans lim)⟩,
          (tail.append (linkEvents_normal_of_no_setting plain)).append (linkEvents_normal_of_no_setting plain')⟩,
          at', on'⟩
      · exact .inr ⟨done, owes, control, es,
          ⟨⟨after, (arrive_keeps_receive_limit ran).trans lim⟩, tail.append (linkEvents_normal_of_no_setting plain)⟩,
          fun left => left.append_log.leave (StackAccept.kept_of_offered ((linkConfigRel_logsOwn cfg).kept after)) control
            ⟨leaves, rfl⟩, at_, on⟩
    · have hrel : configuredLinkLogRelForMedium (lm := lm) cfg deviceMtu .Ethernet ahead = Unlimited (DisabledV6EthConfigRel cfg) := by
        simp [configuredLinkLogRelForMedium, h1280]
      simp only [hrel] at rel ⊢
      obtain ⟨⟨eth, lim⟩, tail⟩ := rel
      obtain ⟨a, s', ran, hands, taken⟩ := disabledV6EthConfigRel_arrive now b eth fits
      refine ⟨a, s', ran, hands, ?_⟩
      rcases taken with ⟨es, after, at_, on, _, ref, plain⟩ | ⟨done, owes, control, es, leaves, after, at_, on, plain⟩
      · refine .inl ⟨es, fun open_ => ⟨⟨after open_, (arrive_keeps_receive_limit ran).trans lim⟩,
          tail.append (linkEvents_normal_of_no_setting plain)⟩, at_, on, fun held => absurd (held ▸ ran) (LinkLayerTop.arrive_ne_held b), fun x up why back => ?_⟩
        obtain ⟨s'', es', refused, after', at', on', plain'⟩ := ref x up why back
        exact ⟨s'', es', refused, ⟨⟨after', (refused_keeps_receive_limit refused).trans ((arrive_keeps_receive_limit ran).trans lim)⟩,
          (tail.append (linkEvents_normal_of_no_setting plain)).append (linkEvents_normal_of_no_setting plain')⟩,
          at', on'⟩
      · exact .inr ⟨done, owes, control, es,
          ⟨⟨after, (arrive_keeps_receive_limit ran).trans lim⟩, tail.append (linkEvents_normal_of_no_setting plain)⟩,
          fun left => left.append_log.leave (StackAccept.kept_of_offered ((disabledV6EthConfigRel_logsOwn cfg).kept after)) control
            ⟨leaves, rfl⟩, at_, on⟩

/-- Normal-tail `LinkBundlePack` for `b`, also carrying `LinkLeftOnly`. -/
noncomputable def PublicBase.leftNormalLinkPack {p : PublicProfile} (b : PublicBase p) (l₀ : List LinkConfigEv) :
    LinkBundlePack b.freshLink b.mtu LinkConfigEv where
  r₁ := b.link.r₁
  Rel₁ := LinkLeftNormalFrom b.medium b.linkCfg b.link.r₁ b.link.Rel₁ l₀
  start₁ := ⟨⟨b.link.start₁, .nil_log⟩, StackAccept.LeftOnly.nil []⟩
  m₁ := by
    rw [b.linkRfc, b.linkRel]
    exact configuredLinkRelForMedium_leftNormal_meets_rfc b.linkCfg b.mtu b.linkMtu b.medium l₀ True
  resolving rq hrel := by
    obtain ⟨token, run, next⟩ := b.link.resolving rq hrel.1.1
    refine ⟨token, run, ⟨next, hrel.1.2⟩, ?_⟩
    simpa using hrel.2.append (more := []) (by intro x mem; cases token <;> simp at mem)
  handsV6 hlt := fun s h x ⟨l, hrel⟩ hmem => b.link.handsV6 hlt s h x ⟨l, hrel.1.1⟩ hmem

#print axioms configuredLinkRelForMedium_leftNormal_meets_rfc
#print axioms PublicBase.leftNormalLinkPack

end StackGlue.Poll
