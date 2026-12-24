import IpLayer.Effect.Ip.Unblocked
import IpLayer.Step.DropTo
import IpLayer.Top.Routed.Frame
import IpLayer.Top.Routed.StaticHop4

/-! # The link gave up a next hop of a host with static routes

IP answers the notice `Done`. The host then owes no message to that hop and routes nothing through it
(`IpLayerDropTo.hopLost`), and what holds of IP's state after every call holds after this one. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerDropTo
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

theorem RoutedPaths.past {c : Config} {redir : Option (U32 × U32 × U8 × U32)} {st : HostPaths}
    (h : RoutedPaths c redir st) (hop : List UInt8) : RoutedPaths c (redirectPast hop redir) (pathsPast hop st) where
  failed := h.failed
  learned := h.learned
  entries6 e left := h.entries6 e (List.mem_filter.mp left).1
  entries4 e left v4 := (h.entries4 e (List.mem_filter.mp left).1 v4).imp_left (redirect_entry_past left v4)
  inForce rs rd rt rg is :=
    have ⟨held, other⟩ := redirectPast_eq_some.mp is
    redirect_route_past other (h.inForce rs rd rt rg held)

theorem NoStaleRoute4.past {redir : Option (U32 × U32 × U8 × U32)} {st : HostPaths}
    (h : NoStaleRoute4 redir st) (hop : List UInt8) : NoStaleRoute4 (redirectPast hop redir) (pathsPast hop st) :=
  fun e left v4 => redirect_entry_past left v4 (h e (List.mem_filter.mp left).1 v4)

/-- IP takes the notice of an unreachable next hop, whatever its static routes and its MTU. -/
theorem RoutedInv.arrive_unreachable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {r4 : List routes.Route4} {r6 : List routes.Route6}
    {g4 : List U32} {g6 : List U128} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}
    (h : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) (now : U64)
    (notice : fictionet_interface_packets.AddressUnreachable (Slice U8)) :
    ∃ s', Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
        mem s now (.Unreachable notice) = ok (.Done, s') ∧
      s'.host = { s.host with icmp := s'.host.icmp, redirect4_set := holdsPast s.host notice.next_hop } ∧
      RoutedInv mem c e4 e6 r4 r6 g4 g6 s' (hopLost notice.next_hop q) := by
  obtain ⟨left, dropped⟩ :=
    drop_to_spec mem h.memLaws s.host.icmp q.owed notice.next_hop h.owed h.icmpCountHalf
  obtain ⟨s₁, run⟩ : ∃ s₁, Ip.unreachable mem s notice.next_hop notice.resolution = ok s₁ :=
    ⟨_, unreachable_run dropped.run⟩
  unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
  rw [call_time_eq, bind_ok]
  dsimp only
  rw [run, bind_ok]
  have past : ∀ (deferred_at : U64) retry failed_v6, RoutedInv mem c e4 e6 r4 r6 g4 g6
      { s with
        host := { s.host with icmp := left, redirect4_set := holdsPast s.host notice.next_hop }
        deferred_at, retry, failed_v6 } (hopLost notice.next_hop q) := fun _ _ _ =>
    routedInv_frame h [.icmpQueue, .icmpBytes, .icmpStart, .icmpLen, .redirect4Set, .deferredAt] [.owed, .paths]
      (by ip_frame_same [dropped.count_eq, dropped.size_eq]) (by ip_frame_same) (by
        routed_frame_rest
        case owed => exact dropped.owes
        case last4 => exact fun d nh read => ⟨holdsPast_of_unset (h.last4 d nh read).1, (h.last4 d nh read).2⟩
        case last4Redir => exact fun held => h.last4Redir (held_of_holdsPast held)
        case redirGateway => exact fun held => h.redirGateway (held_of_holdsPast held)
        case owedWire => exact fun f kept => h.owedWire f (List.mem_filter.mp kept).1
        case paths => rw [redirOf_past]; exact h.paths.past _
        case pmtu => exact h.pmtu)
  rcases IpEffect.ip_lower_progress_effect mem s₁ with progress | progress <;>
    (rw [progress, bind_ok]
     obtain ⟨_, again, rfl⟩ := unreachable_ran run
     cases Library.ok_inj (dropped.run.symm.trans again)
     exact ⟨_, rfl, rfl, past _ _ _⟩)

#print axioms RoutedInv.arrive_unreachable

end IpLayerTop
