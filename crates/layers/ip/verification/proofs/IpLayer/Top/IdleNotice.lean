import IpLayer.Effect.Address6
import IpLayer.Effect.Ip.Unblocked
import IpLayer.Effect.Ip.Unreachable
import IpLayer.Effect.Router6
import IpLayer.Lemmas.Host.StaticRouteLifetime
import IpLayer.Step.DropTo
import IpLayer.Top.Idle

/-! # What the link reports leaves an idle IP idle

`Idle.notice`: no report of the link gives an idle IP something to send or a timer. -/

open Aeneas Aeneas.Std Result fictionet_layer_ip IpLayerWire

set_option autoImplicit false

namespace IpLayerTop.Idle

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {s out : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}

private theorem drop_to_empty {owed : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (empty : owed.len = 0#usize)
    (hop : fictionet_core.addresses.Address) : icmp.Icmp.drop_to mem owed hop = ok owed := by
  unfold icmp.Icmp.drop_to
  rw [icmp.Icmp.drop_to_loop.eq_def]
  cases owed
  simp_all

private theorem unreachable (idle : Idle s) {hop : fictionet_core.addresses.Address}
    (run : Ip.unreachable mem s hop = ok out) : Idle out := by
  obtain ⟨_, dropped, rfl⟩ := IpLayerDropTo.unreachable_ran run
  cases Library.ok_inj ((drop_to_empty idle.owes.2 hop).symm.trans dropped)
  exact { idle with }

private theorem silence (idle : Idle s) {silent : Bool} {hop : fictionet_core.addresses.Address}
    (run : IpEffect.afterSilence mem silent now hop s = ok out) : Idle out := by
  unfold IpEffect.afterSilence at run
  split at run
  · rw [IpLayerHost.set_now_route_cache_eq, bind_ok] at run
    obtain ⟨_, rfl, moved⟩ := IpEffect.pass_default_moved run
    rw [moved.host]
    exact { idle with }
  · exact Library.ok_inj run ▸ idle

private theorem address6 (idle : Idle s) {report : fictionet_interface_packets.AddressReport}
    (run : Ip.address6 mem s now report = ok out) : Idle out := by
  obtain ⟨_, -, again | rfl⟩ := IpLayerSix.address6_ran run
  · refine apply6 ?_ again
    exact { idle with }
  · exact { idle with }

private theorem router6 (idle : Idle s) {router : U128} (run : Ip.router6 mem s now router = ok out) : Idle out := by
  by_cases same : s.host.six.router = router
  · exact Library.ok_inj ((IpLayerSix.router6_same same).symm.trans run) ▸ idle
  · refine apply6 ?_ ((IpLayerSix.router6_new same).symm.trans run)
    exact { idle with }

private theorem link_parameters (idle : Idle s) {parameters : fictionet_interface_packets.LinkParameters}
    {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (run : Host.link_parameters mem s.host parameters = ok host) :
    Idle { s with host } := by
  unfold Host.link_parameters at run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  split at run
  · iterate 4 obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    exact { idle with }
  · cases Library.ok_inj run
    exact { idle with }

private theorem lower_progress (idle : Idle s)
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.lower_progress mem s = ok out) :
    Idle out := by
  rcases IpEffect.ip_lower_progress_effect mem s with same | same <;>
    (cases Library.ok_inj (same.symm.trans run); exact { idle with })

theorem notice (idle : Idle s) {below : fictionet_interface_packets.ToIp (Slice U8)} {taken}
    (report : ∀ packet, below ≠ .Packet packet)
    (run : Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused.arrive
      mem s now below = ok (taken, out)) : Idle out := by
  cases below with
  | Packet packet => exact absurd rfl (report packet)
  | Unreachable _ =>
    obtain ⟨_, _, first, next, last, -⟩ := IpEffect.arrive_unreachable_ran run
    exact ((idle.unreachable first).silence next).lower_progress last
  | Address _ =>
    unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused.arrive at run
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, first, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, last, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    exact (idle.address6 first).lower_progress last
  | Parameters _ =>
    unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused.arrive at run
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, first, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, next, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, last, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    exact ((idle.link_parameters first).router6 next).lower_progress last

theorem take_failed_v6 (idle : Idle s) {failure : Option U128}
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.take_failed_v6 mem s =
      ok (failure, out)) : Idle out := by
  rw [IpEffect.ip_take_failed_v6_effect] at run
  cases Library.ok_inj run
  exact { idle with }

#print axioms notice
#print axioms take_failed_v6

end IpLayerTop.Idle
