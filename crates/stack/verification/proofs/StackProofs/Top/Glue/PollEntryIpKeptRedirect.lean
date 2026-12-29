import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollNativePublicConfigureRedirect
import StackProofs.Top.Glue.PollNativeIpAdmissionConfigure
import StackProofs.Top.Glue.PollEntryIpConfigNative
import IpLayer.Top.Admission.Redirect4

/-! # The Redirect that a configuration keeps

`Host.keep_redirect4` runs on a host with the new IPv4 addresses, routes and gateway, before the IPv6 side is
configured. For IPv4 that host answers what the returned one does, so the Redirect it keeps is one that the returned
host may hold. -/

open Aeneas Aeneas.Std Result
open fictionet_stack fictionet_layer_ip IpLayerWire IpLayerHost IpLayerSend
open StackEffect.Tx (ipMem)
open IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {R MB : Usize} {before out : stackOn! lm R MB} {v4 : Array Cidr4 8#usize} {n4 : Usize} {v6 : Array Cidr6 8#usize}
  {n6 : Usize} {routing : fictionet_layer_ip.given.Routing}

/-- The IPv4 side of a reading, without its Redirect. -/
private def fourOf (view : IpAdmissionView) : IpAdmissionView :=
  { view with
    config := { view.config with gateway6 := 0#u128 }, addresses6 := ⟨[], []⟩, routes6 := [], redirect4 := none }

namespace NativeStackConfigureStages

private theorem written_router (stages : NativeStackConfigureStages before v4 n4 v6 n6 routing out) :
    stages.written.redirect4_router = before.ip.host.redirect4_router := by
  have taken : stages.hostTaken.redirect4_router = before.ip.host.redirect4_router := by
    rcases take_redirect4_host_readback stages.takeRedirect with ⟨_, _, same⟩ | ⟨_, same, _⟩ <;> rw [same]
  have addresses := congrArg Host.redirect4_router (configure_loop1_address_frame stages.address4)
  obtain ⟨_, _, _, _, _, routes, _⟩ := StackEffect.install_routes_readback stages.hostV4 before.last_now routing
  have routed := congrArg Host.redirect4_router (Library.ok_inj (stages.routes.symm.trans routes))
  obtain ⟨_, _, configured⟩ := native_configured_readback stages.configureIp
  have configured := congrArg (fun ip : StackEffect.StackIp R MB => ip.host.redirect4_router) configured
  rw [stages.written_eq]
  exact configured.trans (routed.trans (addresses.trans taken))

private theorem kept_four (stages : NativeStackConfigureStages before v4 n4 v6 n6 routing out) :
    fourOf (ipAdmissionView stages.gw.kept) = fourOf (ipAdmissionView stages.written) := by
  rcases keep_redirect4_host_readback stages.keepWritten with same | ⟨r, learned, _, _, _, _, _, _, same⟩
  · rw [same]
  · have router : r.router = stages.written.redirect4_router := by
      rw [stages.written_router]
      rcases take_redirect4_host_readback stages.takeRedirect with ⟨_, none_, _⟩ | ⟨_, _, routed, _, gives⟩
      · cases none_.symm.trans learned
      · cases routed <;> cases gives.symm.trans learned
        rfl
    rw [same, router]
    rfl

private theorem returned_four (stages : NativeStackConfigureStages before v4 n4 v6 n6 routing out) :
    fourOf (ipAdmissionView stages.written) = fourOf (ipAdmissionView out.ip.host) := by
  have rechecked := congrArg (fun host => fourOf (ipAdmissionView host)) (revalidate_owed_host_frame stages.recheckKept)
  have six := congrArg (fun ip : StackEffect.StackIp R MB => fourOf (ipAdmissionView ip.host))
    (IpLayerDropTo.native_configure6_field_frame (ipMem R MB) before.last_now stages.valid6 routing.gateway6
      stages.configure6)
  rw [stages.returned_layers.2.1]
  exact (six.trans (rechecked.trans stages.kept_four)).symm

/-- A configuration changes no router in whose place a Redirect stands. -/
theorem keeps_redirect_router (stages : NativeStackConfigureStages before v4 n4 v6 n6 routing out) :
    out.ip.host.redirect4_router = before.ip.host.redirect4_router :=
  (congrArg IpAdmissionView.router4 stages.returned_four).symm.trans stages.written_router

private theorem written_reads (stages : NativeStackConfigureStages before v4 n4 v6 n6 routing out)
    (fits6 : before.ip.host.v6_len.val ≤ 4) :
    IpAdmissionReads (ipMem R MB) stages.written (ipAdmissionView stages.written) := by
  obtain ⟨fits4, same6, _⟩ := stages.recheck4_host
  have counts : (stages.gw.kept.v4_len, stages.gw.kept.v6_len) = (stages.written.v4_len, stages.written.v6_len) := by
    rcases keep_redirect4_host_readback stages.keepWritten with same | ⟨_, _, _, _, _, _, _, _, same⟩ <;> rw [same]
  obtain ⟨count4, count6⟩ := Prod.mk.inj counts
  exact ipAdmissionView_reads _ (count4 ▸ fits4) (by rw [← count6, same6]; exact fits6)

/-! The host that `Host.keep_redirect4` runs on answers from the IPv4 side of the returned host. -/

theorem written_sends4 (stages : NativeStackConfigureStages before v4 n4 v6 n6 routing out)
    (fits6 : before.ip.host.v6_len.val ≤ 4) (source : U32) :
    Host.sends_from4 (ipMem R MB) stages.written source = ok ((ipAdmissionView out.ip.host).sends4 source) :=
  ((stages.written_reads fits6).sends4_run source).trans
    (congrArg (fun view : IpAdmissionView => ok (view.sends4 source)) stages.returned_four :)

theorem written_routes4_by (stages : NativeStackConfigureStages before v4 n4 v6 n6 routing out)
    (fits6 : before.ip.host.v6_len.val ≤ 4) (router destination : U32) (clock : U64) :
    Host.routes4_by (ipMem R MB) stages.written router destination clock =
      ok (decide (staticOrDefault4 out.ip.host.config (liveAddrs4 out.ip)
        (selectRoute4 (triedRoutes4 out.ip) destination clock) = some router)) :=
  (routes4_by_run ((stages.written_reads fits6).route4_run destination clock) router).trans
    (congrArg (fun view : IpAdmissionView => ok (decide (staticOrDefault4 view.config view.addresses4
      (selectRoute4 view.tried4 destination clock) = some router))) stages.returned_four)

theorem written_direct4 (stages : NativeStackConfigureStages before v4 n4 v6 n6 routing out)
    (fits6 : before.ip.host.v6_len.val ≤ 4) (source destination : U32) :
    Host.is_direct4 (ipMem R MB) stages.written source destination =
      ok ((ipAdmissionView out.ip.host).takes4 source && takenDirect4 (liveAddrs4 out.ip) source destination ||
        direct4 (hostOf out.ip.host.config (liveAddrs4 out.ip) ⟨[], []⟩ [] []) (natBytes 4 source.val)
          (natBytes 4 destination.val)) :=
  ((stages.written_reads fits6).direct4_run source destination).trans
    (congrArg (fun view : IpAdmissionView => ok (view.takes4 source && takenDirect4 view.addresses4 source destination ||
      direct4 (hostOf view.config view.addresses4 ⟨[], []⟩ [] []) (natBytes 4 source.val) (natBytes 4 destination.val)))
      stages.returned_four :)

/-- The IPv4 addresses that `Host.keep_redirect4` reads are the returned host's. -/
theorem written_addresses4 (stages : NativeStackConfigureStages before v4 n4 v6 n6 routing out) :
    stages.written.v4.val.take stages.written.v4_len.val = liveAddrs4 out.ip :=
  congrArg IpAdmissionView.addresses4 stages.returned_four

theorem written_fits4 (stages : NativeStackConfigureStages before v4 n4 v6 n6 routing out)
    (fits6 : before.ip.host.v6_len.val ≤ 4) : stages.written.v4_len.val ≤ 4 := by
  obtain ⟨_, read, fits, _⟩ := (stages.written_reads fits6).addresses4
  cases Library.ok_inj read
  simpa using fits

theorem written_broadcast_hop4 (stages : NativeStackConfigureStages before v4 n4 v6 n6 routing out)
    (fits6 : before.ip.host.v6_len.val ≤ 4) (gateway : U32) :
    fictionet_layer_ip.v4.broadcast_hop4 (ipMem R MB) stages.written gateway =
      ok (bcastHop4 (liveAddrs4 out.ip) gateway) := by
  obtain ⟨_, run, meaning⟩ := Library.ok_of_spec (broadcast_hop4_spec (ipMem R MB) stages.written
    stages.written.v4.to_slice rfl (by simpa using stages.written_fits4 fits6) gateway)
  rw [run, meaning, Array.val_to_slice, stages.written_addresses4]

/-- The Redirect that the returned host holds is one it may hold. -/
theorem returned_redirect (stages : NativeStackConfigureStages before v4 n4 v6 n6 routing out)
    (fits6 : before.ip.host.v6_len.val ≤ 4) (set : out.ip.host.redirect4_set = true) :
    RoutedRedirect out.ip.host.config (liveAddrs4 out.ip) (triedRoutes4 out.ip) out.ip.host.redirect4_src
      out.ip.host.redirect4_dst out.ip.host.redirect4_gw out.ip.host.redirect4_router := by
  obtain ⟨_, _, sends, _, narrow, _, routed, off⟩ :=
    (stages.returned_redirect_of_original_iff _ _ _ _).mp ⟨set, rfl, rfl, rfl, rfl⟩
  rw [stages.written_sends4 fits6] at sends
  rw [stages.written_broadcast_hop4 fits6] at narrow
  rw [← stages.keeps_redirect_router, stages.written_routes4_by fits6] at routed
  rw [stages.written_direct4 fits6] at off
  exact .of_view (view := ipAdmissionView out.ip.host) (Library.ok_inj sends) (Library.ok_inj narrow)
    (of_decide_eq_true (Library.ok_inj routed)) (Library.ok_inj off)

end NativeStackConfigureStages

end StackGlue.Poll
