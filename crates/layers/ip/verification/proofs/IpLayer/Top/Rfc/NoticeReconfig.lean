import IpLayer.Lemmas.SpecFields.WholeAnyIds4
import IpLayer.Top.Rfc.IpArrives
import IpLayer.Top.Rfc.Hosts
import IpLayer.Top.Rfc.IpRelDeferred
import IpLayer.Step.Send
import IpLayer.Lemmas.Reconfig.Inv
import IpLayer.Top.SameWay

/-! # A link notice that reconfigures IP meets `rfc/ip`'s host

`reconfigured_arrives`: when a link notice (a new default router, an address report that changes
a mark) makes `Ip::apply6` reconfigure IP, the arrival meets `Machines.Calls.MeetsRfc`'s `arrive`
clause (`IpArrives`): the RFC host is `Whole.Reconfigured`, and IP is related to it under the
configuration with the new IPv6 gateway and addresses. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble
open IpLayerSend IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- A native default router is the one `rfc/ip` names only when they are equal. -/
theorem routerOf_inj {a b : U128} (h : routerOf a = routerOf b) : a = b := by
  unfold routerOf at h
  have lt : ∀ x : U128, x.val < 2 ^ 128 := fun x => by have := x.hBounds; simpa using this
  by_cases ha : a = 0#u128 <;> by_cases hb : b = 0#u128 <;> simp only [ha, hb, ↓reduceIte,
    reduceCtorEq, Option.some.injEq] at h
  · rw [ha, hb]
  · exact UScalar.eq_of_val_eq (natBytes16_inj _ _ (lt _) (lt _) h)

/-- A router other than the one held is another table. -/
theorem router_differs {six : Whole.Six} {old new : U128} (held : six.router = routerOf old) (differs : old ≠ new) :
    { six with router := routerOf new } ≠ six := fun same =>
  differs (routerOf_inj ((congrArg Whole.Six.router same).trans held)).symm

/-- A link notice that makes `Ip::apply6` reconfigure IP meets the RFC host's rule. From the
related state `(s, q)`, the arrival first takes the IP state to `s1` and the RFC state to `q1`
(the link parameters' MTU, or nothing), with the configured table `six1` (a new mark or a new
router), against `rfc/ip`'s addresses and router `v`; `Ip::apply6` then reconfigures IP (`post`),
and `Ip::lower_progress` ends the call (`run`). The RFC host takes the one event `ev`, which
leaves the host `Reconfigured` for `v` (`step`), takes `b` from below and nothing else, and has
no time. -/
theorem reconfigured_arrives (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (H : Whole.Hosts)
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
    IpArrives mem H c₀ e4 g4 g6 ct s l h now b := by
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
  refine ⟨.Done, s3, run s3 hlower, trivial, Or.inl ⟨[ev], ⟨fun _ => ⟨_, _, hgw, _,
    { aged := ?_, runs := hrun3C, host := ⟨hH3, hrq.host.grows, hheld⟩, inv := hinv3, v6_entries := ?_, kept := ?_,
      now_eq := ?_ }⟩,
    (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; rw [htime] at ht'; cases ht'),
    (onTime_of_runs mem H _ e4 _ g4 g6 s s3 l _ q _ hrun hrq.inv hH3 hrun3 hinv3 _
        (fun x hx _ ht' => by simp only [List.mem_singleton] at hx; subst hx; rw [htime] at ht'; cases ht')),
    (fun h => by cases h), (fun _ h => by cases h), (fun h => by cases h)⟩⟩⟩
  · show ReasmV6Entries _ q1.reasm
    rw [hreasm1]; exact hrq.v6_entries
  · exact kept_step hrun3 hrq.kept hb ha hu hd
  · rw [hnow3, latest_append, latest_singleton_none _ _ htime, ← hrq.now_eq]; simp
  · show q1.aged = s3.host.now.val
    rw [haged1, hnow3]; exact hrq.aged

end IpLayerTop
