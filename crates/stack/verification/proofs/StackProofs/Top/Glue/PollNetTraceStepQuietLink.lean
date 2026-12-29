import StackProofs.Top.Glue.PollNetTraceModel
import StackProofs.Top.Glue.PollNetTraceStepQuietEventCore
import LinkLayer.Top.Form.BareIp.Meets
import LinkLayer.Top.Form.DisabledV6.Meets
import LinkLayer.Top.Form.Ethernet.Meets

/-! # Normal-tail `LinkBundlePack` for every native Link medium

Packages the three per-medium normal-tail `MeetsRfc` theorems (`BareIpConfigRel`,
`LinkConfigRel`, `DisabledV6EthConfigRel`) into a `LinkBundlePack` for any
`PublicBase` and starting Link log `l₀`, ensuring every Link event emitted
during non-configure poll steps is `.normal _`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls
open StackHeadlineJoin
open LinkLayerForm
open LinkReceiveLimit (Unlimited)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

/-- Normal-tail `MeetsRfc` for the Link relation selected by `medium` and `deviceMtu`. -/
theorem configuredLinkRelForMedium_normal_meets_rfc
    (cfg : _root_.Link.Calls.Config) (deviceMtu : U32) (hmtu : cfg.deviceMtu = deviceMtu.val)
    (medium : fictionet_layer_link.Medium) (l₀ : List LinkConfigEv) (ahead : Prop := False) :
    MeetsRfc lm.takes StackHeadlineJoin.linkApi (linkConfigRfc cfg)
      _root_.Link.Calls.linkReading (_root_.Link.Calls.linkMaxFrameFor deviceMtu)
      (fun _ _ => True) RfcFormIpReading.ipBack
      (LinkNormalFrom (configuredLinkLogRelForMedium cfg deviceMtu medium ahead) l₀)
      _root_.Link.Calls.linkSized (_root_.Link.Calls.linkSizedDownFor deviceMtu) := by
  cases medium with
  | Ip => exact bareIpLog_normal_meets_rfc_for_bundle (ahead := ahead) (c₀ := cfg) deviceMtu hmtu l₀
  | Ethernet =>
    by_cases h1280 : 1280 ≤ deviceMtu.val
    · have hrel : configuredLinkLogRelForMedium (lm := lm) cfg deviceMtu .Ethernet ahead = Unlimited (LinkConfigRel cfg) := by
        simp [configuredLinkLogRelForMedium, h1280]
      rw [hrel]
      exact linkConfigRel_normal_meets_rfc_for_bundle (c₀ := cfg) deviceMtu hmtu l₀
    · have hrel : configuredLinkLogRelForMedium (lm := lm) cfg deviceMtu .Ethernet ahead = Unlimited (DisabledV6EthConfigRel cfg) := by
        simp [configuredLinkLogRelForMedium, h1280]
      rw [hrel]
      exact disabledV6EthConfigRel_normal_meets_rfc_for_bundle (c₀ := cfg) deviceMtu hmtu l₀

/-- Normal-tail `LinkBundlePack` for `b`, tracking that every Link event appended
after `l₀` is `.normal _`. -/
noncomputable def PublicBase.normalLinkPack {p : PublicProfile} (b : PublicBase p) (l₀ : List LinkConfigEv) :
    LinkBundlePack b.freshLink b.mtu LinkConfigEv where
  r₁ := b.link.r₁
  Rel₁ := LinkNormalFrom b.link.Rel₁ l₀
  start₁ := ⟨b.link.start₁, .nil_log⟩
  m₁ := by
    rw [b.linkRfc, b.linkRel]
    exact configuredLinkRelForMedium_normal_meets_rfc b.linkCfg b.mtu b.linkMtu b.medium l₀ True
  resolving rq hrel := by
    obtain ⟨token, run, next⟩ := b.link.resolving rq hrel.1
    exact ⟨token, run, next, hrel.2⟩
  handsV6 hlt := fun s h x ⟨l, hrel⟩ hmem => b.link.handsV6 hlt s h x ⟨l, hrel.1⟩ hmem

#print axioms configuredLinkRelForMedium_normal_meets_rfc
#print axioms PublicBase.normalLinkPack

end StackGlue.Poll
