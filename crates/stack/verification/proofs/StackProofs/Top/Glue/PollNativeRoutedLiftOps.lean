import IpLayer.Lemmas.Queue.Front
import StackProofs.Top.Glue.PollNativeRoutedLiftBase
import StackProofs.Top.Glue.PollEntryIpNativePreparedEmit
import StackProofs.Top.Glue.PollEntryIpNativeMinMtuCompat
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedRfc
import IpLayer.Step.PathReport
import StackProofs.Lemmas.IpLessons
import IpLayer.Lemmas.Queue.Pop
import StackProofs.Top.Glue.PollEntryIpNativeRouted
import StackProofs.Top.Glue.PollEntryIpNativeHeaderBase
import IpLayer.Top.SetNow

/-! Lifted non-header / non-arrival operations on `IpNativeRoutedInv`:
* `Ip.set_acquiring4`, `Ip.max_sizes4`, `Ip.wake`,
* Prepared-frame `emit` & `unsent` on `IpNativeRoutedInv` / `IpNativeRoutedStep`. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble
open IpLayerV4 IpLayerV6 IpLayerPmtu IpLayerPathReport
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

section RoutedLiftOps

variable {im : IpMemory}

/-- Helper projecting `IpNativeRoutedInv` to `IpNativeEvolvedInv` by clearing the
Redirect slot and route cache when an operation is Redirect-blind. -/
theorem IpNativeRoutedInv.toEvolvedCleared {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState im} {q : Whole.State}
    (hinv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q) :
    IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6
      { s with host := { s.host with redirect4_set := false, last4 := (0#u32, none) } }
      { q with paths := { q.paths with routes := [] } } :=
  { hinv with
    pmax := hinv.pmax.frame rfl rfl rfl
    last4 := fun _ _ h => by simp at h
    last4Redir := fun _ => rfl
    redirGateway := fun h => by simp at h
    routeCache := ⟨fun _ => rfl, hinv.routeCache.last6_valid⟩
    paths := ⟨hinv.paths.failed, hinv.paths.learned, (fun _ h => nomatch h), (fun _ h => nomatch h),
      (fun _ _ _ _ h => by simp [redirOf] at h)⟩ }

/-- `Ip.max_sizes4` on `IpNativeRoutedInv` (identical behavior, Redirect-blind). -/
theorem ipNativeRoutedInv_max_sizes4
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState im} {q : Whole.State}
    (now : U64) (query : U32 × U32 × U8)
    (hinv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q) (aged : q.aged = s.host.now.val) :
    ∃ ans : U32 × U32,
      Ip.max_sizes4 (ipMem im) s now query = ok ans ∧
      Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
        (.maxSizes ⟨false, natBytes 4 query.1.val, natBytes 4 query.2.1.val, query.2.2.val⟩ ans.1.val ans.2.val) q := by
  obtain ⟨ans, hrun, hstep⟩ := ipNativeEvolvedInv_max_sizes4 now query hinv.toEvolvedCleared aged
  refine ⟨ans, ?_, by simpa [Whole.Step, MaxSizesWithPmtu4, MaxSizes4, HostPaths.sendLimit, HostPaths.estimate, HostPaths.pmtuOf, HostPaths.pathOf] using hstep⟩
  unfold Ip.max_sizes4 at hrun ⊢; exact hrun

/-- Exact live IPv4 next-hop lookup on `IpNativeRoutedInv`. -/
theorem IpNativeRoutedInv.next_hop4_lookup
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState im} {q : Whole.State}
    (h : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q)
    (src dst : U32) (tos : U8) (now : U64)
    (own : OwnSource4 (ipMem im) s.host src) :
    ∃ hopOpt : Option U32,
      ConfiguredHop4 c e4 r4 s.host.redirect4_router (redirOf s.host) now src dst tos hopOpt ∧
      Host.next_hop4_for_at (ipMem im) s.host src dst tos now = ok hopOpt := by
  obtain ⟨s4, hs4, hs4le, hs4eq⟩ := h.addr4
  obtain ⟨sg, hlpm, hspec⟩ :=
    next_hop4_for_at_static_spec (ipMem im) s.host s4 s.host.routes4.to_slice
      hs4 hs4le rfl src dst tos now own
  obtain ⟨res, hrun, hres⟩ := ok_of_spec hspec
  rw [h.cfgEq, hs4eq] at hres
  rw [Array.val_to_slice] at hlpm
  replace hlpm := longest4_tried (ip := s) hlpm
  rw [h.routes4Take] at hlpm
  exact ⟨res, ⟨sg, hlpm, hres⟩, hrun⟩

/-- `Host.payload_max6` readback on `IpNativeRoutedInv`. -/
theorem IpNativeRoutedInv.payload_max6_at
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState im} {q : Whole.State}
    (h : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q)
    (T : U64) (aged : s.host.has_pmtu6 = true → q.aged = T.val)
    (d : U128) (src : List UInt8) (tos : Nat) :
    ∃ r : U32, Host.payload_max6 (ipMem im) { s.host with now := T } d = ok r ∧
      r.val + 40 = min 65575 (min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
        (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6)) ⟨true, src, natBytes 16 d.val, tos⟩)) :=
  ip_payload_max6_of_readback (nativeConfigOk_mtu4_ge_68 h.cfgOk).1 h.pmax h.pmtu T aged d src tos

end RoutedLiftOps

#print axioms IpNativeRoutedInv.next_hop4_lookup
#print axioms IpNativeRoutedInv.payload_max6_at
#print axioms IpNativeRoutedInv.toEvolvedCleared
#print axioms ipNativeRoutedInv_max_sizes4

end StackGlue.Poll
