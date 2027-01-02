import IpLayer.Lemmas.SpecFields.WholeAnyIds4
import IpLayer.Top.Rfc.NoticeDone
import IpLayer.Top.Rfc.Hosts
import IpLayer.Top.Rfc.IpRelDeferred
import IpLayer.Step.Send
import IpLayer.Lemmas.Reconfig.Inv
import IpLayer.Top.SameWay

/-! # A link notice that reconfigures IP, exactly (`reconfigured_done`)

`reconfigured_done`: when a link notice makes `Ip::apply6` reconfigure IP, IP answers `Done`
(`NoticeDone`), the RFC host takes the one event `ev` and reaches exactly the state
`Whole.Reconfigured` names: the addresses the link reported unique held (the preferred ones,
then the deprecated ones), the IPv6 route cache entries dropped, and the owed messages
revalidated against the new addresses and gateway; IP is related to it under the configuration
with the new IPv6 gateway (`gatewayOf six1`) and addresses (`assignedFrom six1 0`). The IP state
after the call is the one `Ip::apply6` leaves, but for the deferral `lower_progress` may clear. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble
open IpLayerSend IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- A link notice that makes `Ip::apply6` reconfigure IP, exactly: from the related state
`(s, q)`, the arrival first takes the IP state to `s1` and the RFC state to `q1`, with the
configured table `six1` (a new mark or a new router) against `rfc/ip`'s addresses and router `v`;
`Ip::apply6` then reconfigures IP to `s2` (`post`), and `Ip::lower_progress` ends the call
(`run`). IP answers `Done` with `s3`, which is `s2` but for the deferral; the RFC host takes `ev`
and reaches exactly the reconfigured state. -/
theorem reconfigured_done (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (H : Whole.Hosts)
    (c₀ : Config) (e4 : List Cidr4) (g4 : List U32) (g6 : List U128) {ct : Whole.State → Prop}
    (hH : HostsOf H c₀ e4 g4 g6)
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {l : List Whole.Ev} {h : List IpEv} {now : U64}
    {b : fictionet_interface_packets.ToIp (Slice U8)}
    {c : Config} {e6 : Addresses6} (hc : GatewayOf c₀ c) {q : Whole.State}
    (hrq : IpRelAt mem H c e4 e6 g4 g6 ct (V6ZeroStored (protocolConfig6 (hostOf c e4 e6 g4 g6))) s l h q)
    (s1 : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q1 : Whole.State) (hinv1 : IpInv mem c e4 e6 g4 g6 s1 q1)
    (hnow1 : s1.host.now = s.host.now) (hids1 : s1.host.ident4 = s.host.ident4)
    (haged1 : q1.aged = q.aged) (hreasm1 : q1.reasm = q.reasm) (howed1 : q1.owed = q.owed)
    (six1 : Configured6) (haddr : six1.addresses = s1.host.six.addresses) (hlen : six1.len = s1.host.six.len)
    (v : Whole.Six) (hconf : v.configured = IpLayerSend.configuredOf six1)
    (hvgw : v.gateway = routerOf six1.gateway) (hvrt : v.router = routerOf six1.router)
    (ev : Whole.Ev) (step : ∀ q', Whole.Reconfigured H q1 v q' → Whole.HostStep H ipChoices q ev q')
    (htime : (Whole.wholeAnyIds4 H ipChoices).time ev = none)
    (hb : [ev].flatMap (Whole.wholeAnyIds4 H ipChoices).below =
      Machines.Calls.tookBelow RfcFormIpReading.ipReading h (.below b :: Machines.Calls.answer .Done : List IpEv))
    (ha : [ev].flatMap (Whole.wholeAnyIds4 H ipChoices).above =
      Machines.Calls.tookAbove RfcFormIpReading.ipReading h (.below b :: Machines.Calls.answer .Done : List IpEv))
    (hu : List.Forall₂ RfcFormIpReading.ipReading.up
      (Machines.Calls.ups (.below b :: Machines.Calls.answer .Done : List IpEv))
      ([ev].flatMap (Whole.wholeAnyIds4 H ipChoices).up))
    (hd : List.Forall₂ RfcFormIpReading.ipReading.down
      (Machines.Calls.downs (.below b :: Machines.Calls.answer .Done : List IpEv))
      ([ev].flatMap (Whole.wholeAnyIds4 H ipChoices).down))
    (s2 : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (post : IpLayerSix.Apply6Post mem { s1 with host := { s1.host with six := six1 } } (callNow now) q1.owed s2)
    (run : ∀ s3, Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.lower_progress mem s2 = ok s3 →
      (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused mem).arrive s now b = ok (.Done, s3))
    (silent : ev.Silent4 := by rfl) :
    ∃ s3, NoticeDone mem H { c with gateway6 := IpLayerSix.gatewayOf six1 } e4
        ⟨IpLayerSix.assignedFrom six1 0, IpLayerHost.configuredCidrs six1, IpLayerHost.duplicateCidrs six1⟩ g4 g6 ct s l h now b ev s3
        { q1 with
          six := { v with held := v.assigned }
          paths := { q1.paths with routes := q1.paths.routes.filter (fun e => !e.key.ipv6) }
          owed := IpLayerTop.recheckAll
            (IpLayerDropTo.revalidate_frame6 (IpLayerSix.gatewayOf six1)
              ⟨IpLayerSix.assignedFrom six1 0, IpLayerHost.configuredCidrs six1, IpLayerHost.duplicateCidrs six1⟩) q1.owed } ∧
      s3 = { s2 with deferred_at := s3.deferred_at, retry := s3.retry } := by
  have hrun := hrq.runsInit
  have hnow2 : s2.host.now = s.host.now := by rw [post.shape]; exact hnow1
  have hinv2 := IpLayerReconfig.ipInv_reconfig mem c e4 e6 g4 g6 s1 q1 hinv1 six1 haddr hlen v hconf hvgw
    hvrt (callNow now) s2 post
  obtain ⟨s3, hlower, hhost, hinv3⟩ := ipInv_lower_progress hinv2
  have hnow3 : s3.host.now = s.host.now := by rw [hhost]; exact hnow2
  have hgw : GatewayOf c₀ { c with gateway6 := IpLayerSix.gatewayOf six1 } := by
    unfold GatewayOf at hc ⊢
    conv_lhs => rw [hc]
  have hH3 := hostsOf_now hH hgw hinv3.six hinv3.gateway4 hinv3.loopback hinv3.timeout4
  have hkept := IpLayerDropTo.revalidated6_owed { c with gateway6 := IpLayerSix.gatewayOf six1 } e4
    ⟨IpLayerSix.assignedFrom six1 0, IpLayerHost.configuredCidrs six1, IpLayerHost.duplicateCidrs six1⟩ g4 g6 _ _
    (IpLayerReconfig.pathsInv_strip6 (c := c) (c' := { c with gateway6 := IpLayerSix.gatewayOf six1 })
      rfl rfl hinv1.paths) hinv1.owed.sameWay
  have hstep := step _ ⟨_, by
    rw [show H.now { q1 with six := { v with held := v.assigned } } = _ from hH3]
    exact hkept, rfl⟩
  have hheld := IpLayerOwedKept.revalidated_held hinv1 (by rw [howed1]; exact hrq.host.owed) hkept
  have hrun3C := hrq.runs.snoc (Whole.hostStepAnyIds4_of_hostStep hstep)
    (IpLayerId4.IdsStep.kept silent (by rw [hhost, post.shape]; exact hids1) hnow3)
  have hrun3 := hrun3C.runs
  refine ⟨s3, { arrive := run s3 hlower, at_ := ?_, onTime := ?_, rel := ?_ }, lower_progress_shape mem hlower⟩
  · exact fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; rw [htime] at ht'; cases ht'
  · exact onTime_of_runs mem H _ e4 _ g4 g6 s s3 l _ q _ hrun hrq.inv hH3 hrun3 hinv3 _
      (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; rw [htime] at ht'; cases ht')
  · exact
      { aged := by
          show q1.aged = s3.host.now.val
          rw [haged1, hnow3]; exact hrq.aged
        runs := hrun3C
        host := ⟨hH3, hrq.host.grows, hheld⟩
        inv := hinv3
        v6_entries := by
          show ReasmV6Entries _ q1.reasm
          rw [hreasm1]; exact hrq.v6_entries
        kept := kept_step hrun3 hrq.kept hb ha hu hd
        now_eq := by rw [hnow3, latest_append, latest_singleton_none _ _ htime, ← hrq.now_eq]; simp }

end IpLayerTop
