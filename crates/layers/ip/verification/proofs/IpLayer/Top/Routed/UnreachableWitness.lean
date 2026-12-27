import IpLayer.Top.Routed.Unreachable
import LayerIpAcceptance.HostFixture

/-! A started host holds a Redirect through `router`, and its link gives `router` up, seen through
`RoutedInv.arrive_unreachable`: the Redirect ends. The rules' state with the route still in it is not the
host's any more. When another hop is given up, the Redirect stays. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host
open IpLayerAcceptance

set_option autoImplicit false

namespace IpLayerTop.UnreachableWitness

def router : U32 := 3221225987#u32
def other : U32 := 3221225988#u32
def destination : U32 := 3325256705#u32

def notice (hop : U32) : fictionet_interface_packets.AddressUnreachable (Slice U8) :=
  { next_hop := .V4 (core.num.U32.to_be_bytes hop), silent := false, packet := slOf [] }

theorem redirect_ends : ∃ (ip : Ip Unit (Slice Cidr4) (Slice Cidr6) (Slice routes.Route4) (Slice routes.Route6)
      (Slice reasm.Slot) (Slice U8) (Slice icmp.Message) (Slice U8) (Slice PathMtu4) (Slice Pmtu6))
    (q : Whole.State) (ended stays : Ip Unit _ _ _ _ _ _ _ _ _ _),
    ip.host.redirect4_set = true ∧
    Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
      testMem ip 0#u64 (.Unreachable (notice router)) = ok (.Done, ended) ∧ ended.host.redirect4_set = false ∧
    ¬ RoutedPaths ended.host.config (redirOf ended.host) q.paths ∧
    Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
      testMem ip 0#u64 (.Unreachable (notice other)) = ok (.Done, stays) ∧ stays.host.redirect4_set = true := by
  obtain ⟨started, start⟩ := ip_starts_net_default
  obtain ⟨g4, g6, built⟩ := IpLayerBuild.ip_build_spec testMem testMem_laws hostCfg hostLimits hostArenas
    hostAddrs4 hostAddrs6 emptyG4 emptyG6 started start
  obtain ⟨q, old⟩ : ∃ q, RoutedInv testMem hostCfg hostAddrs4.val ⟨hostAddrs6.val, hostAddrs6.val⟩ [] [] g4 g6 started q :=
    ⟨_, .of_ipInv built.inv⟩
  let entry : RouteEntry :=
    ⟨⟨false, natBytes 4 hostV4.address.val, natBytes 4 destination.val, (0#u8 : U8).val⟩, natBytes 4 router.val⟩
  let ip := { started with host := { started.host with
    redirect4_set := true, redirect4_src := hostV4.address, redirect4_dst := destination, redirect4_tos := 0#u8
    redirect4_gw := router, last4 := (0#u32, none) } }
  let paths : HostPaths := { q.paths with routes := [entry] }
  have inv : RoutedInv testMem hostCfg hostAddrs4.val ⟨hostAddrs6.val, hostAddrs6.val⟩ [] [] g4 g6 ip { q with paths } :=
    routedInv_frame old [.redirect4Set, .redirect4Src, .redirect4Dst, .redirect4Tos, .redirect4Gw, .last4] [.paths]
      (by ip_frame_same) (by ip_frame_same) (by
        routed_frame_rest
        case last4 => exact fun _ _ read => nomatch read
        case last4Redir => exact fun _ => rfl
        case redirGateway => exact fun _ => show bcastHop4 hostAddrs4.val router = false by decide
        case routeCache => exact ⟨fun no => absurd rfl no, old.routeCache.last6_valid⟩
        case paths => exact {
          failed := old.paths.failed, learned := old.paths.learned
          entries6 := fun e member six => by rw [List.mem_singleton.mp member] at six; cases six
          entries4 := fun e member _ => by
            rw [List.mem_singleton.mp member]
            exact .inl ⟨_, _, _, _, rfl, rfl, rfl⟩
          inForce := fun _ _ _ _ held => by cases held; simp [paths, HostPaths.route, entry, ip] }
        case pmtu => exact old.pmtu)
  obtain ⟨ended, run, ⟨_, host⟩, left⟩ := inv.arrive_unreachable ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ 0#u64 (notice router)
  obtain ⟨stays, run', ⟨_, host'⟩, _⟩ := inv.arrive_unreachable ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ 0#u64 (notice other)
  have gone : ended.host.redirect4_set = false :=
    (congrArg (·.redirect4_set) (show ended.host = _ from host)).trans (by simp [IpLayerDropTo.holdsPast, notice, addrOf_v4, ip])
  refine ⟨ip, { q with paths }, ended, stays, rfl, run, gone, fun wrong => ?_, run', ?_⟩
  · rcases wrong.entries4 entry (List.mem_singleton_self _) rfl with ⟨_, _, _, _, held, _⟩ | ⟨default, _⟩
    · simp [redirOf, gone] at held
    · rw [left.cfgEq] at default
      exact default rfl
  · refine (congrArg (·.redirect4_set) (show stays.host = _ from host')).trans ?_
    simp only [IpLayerDropTo.holdsPast, notice, addrOf_v4, ip]
    decide

end IpLayerTop.UnreachableWitness
