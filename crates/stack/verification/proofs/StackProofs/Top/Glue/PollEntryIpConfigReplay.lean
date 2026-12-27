import StackProofs.Effect.Stack.ConfigureLoops
import StackProofs.Top.Glue.PollEntryIpConfigSpec
import StackProofs.Top.Glue.PollNativeConfigureOwed

/-! Native-compatible `IpRoutesStep` instances (`PollEntryRoutesSpec.lean`),
stage-by-stage `Stack.configure` IP-side replay, effective lookup witnesses,
pending IP-to-transport report replay (`take_failed_v6`, `host.icmp`, `pull`),
and nested four-layer chain history lifts under `IpConfigRel`. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open IpLayerSix (installedSix)

set_option autoImplicit false

namespace StackGlue.Poll

/-! ## Section 1: Native-Compatible `IpRoutesStep` Instances & Exact Scope -/

section IpRoutesStepInstances

variable {R MB : Usize}

/-- A native step that writes nothing the history tells of keeps `IpConfigRel` with the
same history: it needs the stable fields, the bounds, and the messages owed after it. -/
theorem IpConfigRel.keeps {hosts : Whole.Hosts} {ctor : Whole.State → Prop}
    {ip ip' : StackDriven.IpState R MB} {g₂ : List IpConfigEv} {h₂ : List IpControlEv}
    (rel : IpConfigRel hosts ctor ip g₂ h₂) (stable : IpConfigStable ip ip')
    (bounds : IpLiveBounds ip → IpLiveBounds ip')
    (owed : ∀ frames, Owes (StackEffect.Tx.ipMem R MB) ip.host.icmp frames →
      ∃ after, Owes (StackEffect.Tx.ipMem R MB) ip'.host.icmp after) :
    IpConfigRel hosts ctor ip' g₂ h₂ := by
  obtain ⟨q, liveOwed, body⟩ := rel
  obtain ⟨after, owes⟩ := owed liveOwed body.live_owed
  refine ⟨q, after, ?_, body.kept⟩
  cases body.mode with
  | stable c e4 e6 g4 g6 atIp _ =>
    exact .staged c e4 e6 g4 g6 ip atIp stable (bounds body.bounds) owes
  | staged c e4 e6 g4 g6 baseIp baseAt before _ _ =>
    exact .staged c e4 e6 g4 g6 baseIp baseAt (before.trans stable) (bounds body.bounds) owes

/-- Putting a Redirect back answers, and writes only the Redirect's own fields. -/
theorem keep_redirect4_answers {floor : Nat} {ip : StackDriven.IpState R MB}
    (bounds : IpLiveBounds ip floor) (now : U64)
    (learned : Option Redirect4) :
    ∃ after, Host.keep_redirect4 (StackEffect.Tx.ipMem R MB) ip.host now learned = ok after ∧
      (after = ip.host ∨ ∃ r : Redirect4, after = { ip.host with
        redirect4_src := r.source, redirect4_dst := r.destination, redirect4_tos := r.tos,
        redirect4_set := true, redirect4_gw := r.gateway }) := by
  cases learned with
  | none => exact ⟨ip.host, rfl, .inl rfl⟩
  | some r =>
    have read : (StackEffect.Tx.ipMem R MB).coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref
      ip.host.v4 = ok ip.host.v4.to_slice := rfl
    have fits : ip.host.v4_len.val ≤ ip.host.v4.to_slice.length := by
      simpa [Array.to_slice, Slice.length] using bounds.v4Len
    obtain ⟨sends, hSends⟩ := IpLayerDropTo.sends_from4_answers (StackEffect.Tx.ipMem R MB) ip.host
      _ ip.host.routes4.to_slice read fits rfl r.source
    obtain ⟨near, hNear, _⟩ := Library.ok_of_spec (IpLayerV4.on_arrival_net_spec
      (StackEffect.Tx.ipMem R MB) ip.host.config _ ⟨[], []⟩ [] [] ip.host _ read fits rfl r.gateway)
    obtain ⟨wide, hWide, _⟩ := Library.ok_of_spec
      (broadcast_hop4_spec (StackEffect.Tx.ipMem R MB) ip.host _ read fits r.gateway)
    obtain ⟨ours, hOurs⟩ := IpLayerDropTo.sends_from4_answers (StackEffect.Tx.ipMem R MB) ip.host
      _ ip.host.routes4.to_slice read fits rfl r.gateway
    obtain ⟨next, hop⟩ := next_hop4_for_at_total (StackEffect.Tx.ipMem R MB) ip.host _
      ip.host.routes4.to_slice read fits rfl r.source r.destination r.tos now
    unfold Host.keep_redirect4
    simp only [hSends, hNear, hWide, hOurs, hop, bind_ok]
    cases sends
    · exact ⟨ip.host, by simp, .inl rfl⟩
    cases near
    · exact ⟨ip.host, by simp, .inl rfl⟩
    cases wide
    swap
    · exact ⟨ip.host, by simp, .inl rfl⟩
    cases ours
    swap
    · exact ⟨ip.host, by simp, .inl rfl⟩
    by_cases same : r.router = next
    · rw [← same]
      cases hr : r.router with
      | none => exact ⟨ip.host, by simp, .inl rfl⟩
      | some hop =>
        obtain ⟨taken, ours, _⟩ := IpLayerRoutes.any_ip_ours4_rfc (StackEffect.Tx.ipMem R MB) ip.host
          ip.host.v4.to_slice ip.host.routes4.to_slice read rfl fits r.source
        obtain ⟨direct, hDirect, _⟩ := Library.ok_of_spec (is_direct4_taken_spec
          (StackEffect.Tx.ipMem R MB) ip.host ⟨[], []⟩ [] [] _ read fits r.source r.destination ours)
        cases direct
        · exact ⟨_, by simp [hDirect], .inr ⟨r, rfl⟩⟩
        · exact ⟨ip.host, by simp [hDirect], .inl rfl⟩
    · refine ⟨ip.host, ?_, .inl rfl⟩
      cases before : r.router <;> cases next <;> simp_all

end IpRoutesStepInstances

/-! ## Section 2: Stage-by-Stage Native `Stack.configure` IP-Side Replay -/

section ConfigureReplay

variable {R MB : Usize}

/-- The IP state of a native configuration just before its `Ip.configure6`. -/
def beforeSix {self out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {len4 : Usize}
    {addrs6 : Array Cidr6 8#usize} {len6 : Usize} {routing : fictionet_layer_ip.given.Routing}
    (stages : NativeStackConfigureStages self addrs4 len4 addrs6 len6 routing out) :
    StackDriven.IpState R MB :=
  stages.gatewaySet

end ConfigureReplay

/-! ## Section 3: Pending Reports, Recorded Answers, End-to-End Witnesses & `IpInv` Re-Entry -/

section ReportsAndWitnesses

variable {R MB : Usize}

private theorem add4_keeps_aux_fields {host host' : StackHost R MB} {cidr : Cidr4} {added : Bool}
    (hrun : Host.add4 (StackEffect.Tx.ipMem R MB) host cidr = ok (added, host')) :
    host'.groups4 = host.groups4 ∧ host'.groups4_len = host.groups4_len ∧
    host'.groups6 = host.groups6 ∧ host'.groups6_len = host.groups6_len ∧
    host'.limit = host.limit ∧ host'.limit4 = host.limit4 ∧
    host'.ident4 = host.ident4 ∧
    host'.pmtu6 = host.pmtu6 ∧ host'.path_mtu_entries = host.path_mtu_entries ∧
    host'.has_pmtu6 = host.has_pmtu6 ∧ host'.link_mtu6 = host.link_mtu6 ∧
    host'.has_pmtu4 = host.has_pmtu4 ∧ host'.pmtu4 = host.pmtu4 := by
  rw [IpEffect.add4_eq] at hrun
  obtain ⟨⟨_, _⟩, _, hrun⟩ := Library.bind_ok_inv hrun
  change ite _ _ _ = _ at hrun
  split at hrun
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hrun)
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun; obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
    obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun; obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
    obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
    split at hrun
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hrun)
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun; obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hrun)
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end ReportsAndWitnesses

/-! ## Section 4: Nested Four-Layer Chain History Integration (`PollEntryRoutesSpec`) -/

section NestedChain

variable {R MB : Usize}
variable {L₁ U Bl Ab'' Rq₃ Rd Rf Ur₃ Q₁ A₁ Q₃ A₃ KL₁ KL₂ KNet KU : Type}
  {lo : layer.Takes L₁ Bl StackDriven.ToIp Rf fictionet_interface_packets.Taken StackDriven.LinkReq Rd
    fictionet_interface_datagrams.SendRefusal KL₁}
  {up : layer.Takes (StackDriven.IpState R MB) StackDriven.ToIp StackDriven.IpUp
    fictionet_interface_packets.Taken (layer.PairRefusal StackDriven.IpUp StackDriven.Unreachable)
    StackDriven.IpReq StackDriven.LinkReq fictionet_interface_datagrams.SendRefusal KL₂}
  {netTakes : layer.Takes (layer.Chain L₁ (StackDriven.IpState R MB) StackDriven.IpReq StackDriven.LinkReq
    fictionet_interface_datagrams.SendRefusal) Bl StackDriven.IpUp Rf
    (layer.PairRefusal StackDriven.IpUp StackDriven.Unreachable) StackDriven.IpReq Rd
    fictionet_interface_datagrams.SendRefusal KNet}
  {transTakes : layer.Takes U StackDriven.IpUp Ab''
    (layer.PairRefusal StackDriven.IpUp StackDriven.Unreachable) Ur₃ Rq₃ StackDriven.IpReq
    fictionet_interface_datagrams.SendRefusal KU}
  {I₁ : L₁ → List (Ev Bl StackDriven.ToIp StackDriven.LinkReq fictionet_interface_packets.Taken Rd Rf Q₁ A₁
    fictionet_interface_datagrams.SendRefusal) → Prop}
  {upperInv : U → List (Ev StackDriven.IpUp Ab'' Rq₃ Ur₃ StackDriven.IpReq
    (layer.PairRefusal StackDriven.IpUp StackDriven.Unreachable) Q₃ A₃
    fictionet_interface_datagrams.SendRefusal) → Prop}
  {ci : IpControlCall → Bool} {ai : RfcFormIpReading.IpAnswer → Bool}
  {hosts : Whole.Hosts} {ctor : Whole.State → Prop}

local notation "IpInvEx" =>
  fun (s : StackDriven.IpState R MB) (h : List IpControlEv) =>
    ∃ g : List IpConfigEv, IpConfigRel hosts ctor s g h

end NestedChain

end StackGlue.Poll
