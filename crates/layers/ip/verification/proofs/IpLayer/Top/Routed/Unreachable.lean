import IpLayer.Effect.Ip.Unblocked
import IpLayer.Step.DropTo
import IpLayer.Top.Routed.Frame
import IpLayer.Top.Routed.SettleOwed
import IpLayer.Top.Routed.StaticHop4
import IpLayer.Top.Routes.PassDefault

/-! # The link gave up a next hop of a host with static routes

IP answers the notice `Done`. The host then owes no message to that hop and routes nothing through it
(`IpLayerDropTo.hopLost`), and what holds of IP's state after every call holds after this one. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerDropTo
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

theorem RoutedPaths.past {c : Config} {redir : Option (U32 × U32 × U8 × U32)} {router : U32}
    {st : HostPaths} (h : RoutedPaths c redir router st) (hop : List UInt8) :
    RoutedPaths c (redirectPast hop redir) router (pathsPast hop st) where
  failed := h.failed
  learned := h.learned
  entries6 e left := h.entries6 e (List.mem_filter.mp left).1
  entries4 e left v4 := (h.entries4 e (List.mem_filter.mp left).1 v4).imp_left (redirect_entry_past left v4)
  inForce rs rd rt rg is :=
    have ⟨held, other⟩ := redirectPast_eq_some.mp is
    redirect_route_past other (h.inForce rs rd rt rg held)

theorem NoStaleRoute4.past {redir : Option (U32 × U32 × U8 × U32)} {st : HostPaths}
    (h : NoStaleRoute4 redir st) (hop : List UInt8) : NoStaleRoute4 (redirectPast hop redir) (pathsPast hop st) :=
  fun e left v4 =>
    have ⟨rs, rd, rt, rg, is, key, gateway⟩ := h e (List.mem_filter.mp left).1 v4
    ⟨rs, rd, rt, rg, redirect_left left v4 is gateway, key, gateway⟩

variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
  {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
  {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}

/-- IP gives the hop up, and the host owes no message to it and routes nothing through it. -/
theorem RoutedInv.gives_up (h : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) (hop : fictionet_core.addresses.Address) :
    ∃ s', Ip.unreachable mem s hop = ok s' ∧
      s'.host = { s.host with icmp := s'.host.icmp, redirect4_set := holdsPast s.host hop } ∧
      RoutedInv mem c e4 e6 r4 r6 g4 g6 s' (hopLost hop q) := by
  obtain ⟨left, dropped⟩ := drop_to_spec mem h.memLaws s.host.icmp q.owed hop h.owed h.icmpCountHalf
  exact ⟨_, unreachable_run dropped.run, rfl,
    routedInv_frame h [.icmpQueue, .icmpBytes, .icmpStart, .icmpLen, .redirect4Set, .deferredAt] [.owed, .paths]
      (by ip_frame_same [dropped.count_eq, dropped.most_eq, dropped.size_eq]) (by ip_frame_same) (by
        routed_frame_rest
        case owed => exact dropped.owes
        case waits => exact (taken_kept (List.filter_sublist.map _)).trans h.waits
        case last4 => exact fun d nh read => ⟨holdsPast_of_unset (h.last4 d nh read).1, (h.last4 d nh read).2⟩
        case last4Redir => exact fun held => h.last4Redir (held_of_holdsPast held)
        case redirGateway => exact fun held => { h.redirGateway (held_of_holdsPast held) with }
        case owedWire => exact fun f kept => h.owedWire f (List.mem_filter.mp kept).1
        case paths => exact (redirOf_past s.host hop left).symm ▸ h.paths.past _
        case pmtu => exact h.pmtu)⟩

/-- The host that passed a default route over tries its static routes `rows4` and `rows6` in the order that begins behind it. -/
theorem RoutedInv.passed_default {rows4 : List routes.Route4} {rows6 : List routes.Route6}
    {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (h : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q)
    (read4 : ∃ rows, mem.coreconvertAsRefSelf_Routes4SliceRoute4Inst.as_ref s.host.routes4 = ok rows ∧
      rows4 = rows.val.take s.host.routes4_len.val)
    (read6 : ∃ rows, mem.coreconvertAsRefSelf_Routes6SliceRoute6Inst.as_ref s.host.routes6 = ok rows ∧
      rows6 = rows.val.take s.host.routes6_len.val)
    {hop : List UInt8} (passed : PassedDefault rows4 rows6 hop s.host host) :
    RoutedInv mem c e4 e6 (triedOrder (·.prefix_len) host.default4.val rows4)
      (triedOrder (·.prefix_len) host.default6.val rows6) g4 g6 { s with host } q := by
  obtain ⟨table4, run4, rfl⟩ := read4
  obtain ⟨table6, run6, rfl⟩ := read6
  obtain ⟨_, run4', fits4, is4⟩ := h.routes4Take
  obtain ⟨_, run6', fits6, is6⟩ := h.routes6Take
  cases Library.ok_inj (run4.symm.trans run4')
  cases Library.ok_inj (run6.symm.trans run6')
  rw [passed.host]
  exact { h with
    pmax := h.pmax.frame rfl rfl rfl
    redirGateway := fun set => { h.redirGateway set with
      default := fun none_ => (h.redirGateway set).default
        (is4.symm.trans (triedOrder_eq_nil.mpr (triedOrder_eq_nil.mp none_))) }
    routeCache := {
      last4_empty := fun some_ => h.routeCache.last4_empty fun none_ =>
        some_ (triedOrder_eq_nil.mpr (triedOrder_eq_nil.mp (is4.trans none_)))
      last6_valid := fun src dst nh same => by
        rcases passed.last6 with kept | ⟨cleared, -⟩
        · obtain ⟨place, last, until_⟩ := Prod.mk.inj kept |>.imp_right Prod.mk.inj
          have valid := h.routeCache.last6_valid src dst nh (last.symm.trans same)
          rwa [← is6, ← place, ← until_] at valid
        · cases cleared.symm.trans same }
    routes4Take := ⟨table4, run4, fits4, rfl⟩
    routes6Take := ⟨table6, run6, fits6, rfl⟩ }

/-- The link makes progress: IP may forget what waits for it, and nothing else. -/
theorem RoutedInv.lower_progress (h : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) :
    ∃ s', Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.lower_progress mem s = ok s' ∧
      s'.host = s.host ∧ RoutedInv mem c e4 e6 r4 r6 g4 g6 s' q := by
  rcases IpEffect.ip_lower_progress_effect mem s with run | run
  · exact ⟨s, run, rfl, h⟩
  · exact ⟨_, run, rfl, routedInv_frame h [.deferredAt] [] (by ip_frame_same) (by ip_frame_same) (by routed_frame_rest)⟩

/-- What IP does to its host when the link gave `hop` up: the messages owed to it and a Redirect through it go.
When its router was `silent`, the clock moves on to `now` and the default route through it is passed over. -/
def HostGaveUp (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (rows4 : List routes.Route4)
    (rows6 : List routes.Route6) (now : U64) (hop : fictionet_core.addresses.Address) (silent : Bool)
    (before after : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop :=
  ∃ icmp, let left := { before with icmp, redirect4_set := holdsPast before hop }
    if silent then
      ∃ timed, Host.set_now mem left (callNow now) = ok timed ∧ PassedDefault rows4 rows6 (addrOf hop) timed after
    else after = left

/-- IP takes the notice of an unreachable next hop, whatever its static routes and its MTU. -/
theorem RoutedInv.arrive_unreachable {rows4 : List routes.Route4} {rows6 : List routes.Route6}
    (h : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q)
    (read4 : ∃ rows, mem.coreconvertAsRefSelf_Routes4SliceRoute4Inst.as_ref s.host.routes4 = ok rows ∧
      rows4 = rows.val.take s.host.routes4_len.val)
    (read6 : ∃ rows, mem.coreconvertAsRefSelf_Routes6SliceRoute6Inst.as_ref s.host.routes6 = ok rows ∧
      rows6 = rows.val.take s.host.routes6_len.val)
    (now : U64) (notice : fictionet_interface_packets.AddressUnreachable (Slice U8)) :
    ∃ s', Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused.arrive
        mem s now (.Unreachable notice) = ok (.Done, s') ∧
      HostGaveUp mem rows4 rows6 now notice.next_hop (notice.reason matches .NoAnswer) s.host s'.host ∧
      RoutedInv mem c e4 e6 (triedOrder (·.prefix_len) s'.host.default4.val rows4)
        (triedOrder (·.prefix_len) s'.host.default6.val rows6) g4 g6 s' (hopLost notice.next_hop q) := by
  obtain ⟨given, run, host, inv⟩ := h.gives_up notice.next_hop
  have read4 : ∃ rows, mem.coreconvertAsRefSelf_Routes4SliceRoute4Inst.as_ref given.host.routes4 = ok rows ∧
      rows4 = rows.val.take given.host.routes4_len.val := by rw [host]; exact read4
  have read6 : ∃ rows, mem.coreconvertAsRefSelf_Routes6SliceRoute6Inst.as_ref given.host.routes6 = ok rows ∧
      rows6 = rows.val.take given.host.routes6_len.val := by rw [host]; exact read6
  obtain ⟨silent, is⟩ : ∃ silent, (notice.reason matches .NoAnswer) = silent := ⟨_, rfl⟩
  rw [IpEffect.arrive_unreachable_effect notice is, is, run, Std.bind_ok]
  unfold IpEffect.afterSilence HostGaveUp
  cases silent
  · obtain ⟨s', ran, same, left⟩ := inv.lower_progress
    refine ⟨s', by simp [ran], ⟨given.host.icmp, same.trans host⟩, ?_⟩
    obtain ⟨_, run4, -, rfl⟩ := inv.routes4Take
    obtain ⟨_, run6, -, rfl⟩ := inv.routes6Take
    obtain ⟨_, run4', rfl⟩ := read4
    obtain ⟨_, run6', rfl⟩ := read6
    cases Library.ok_inj (run4.symm.trans run4')
    cases Library.ok_inj (run6.symm.trans run6')
    rw [same]; exact left
  · obtain ⟨clocked, timed, same4, same6, len4, len6⟩ : ∃ clocked, Host.set_now mem given.host (callNow now) = ok clocked ∧
        clocked.routes4 = given.host.routes4 ∧ clocked.routes6 = given.host.routes6 ∧
        clocked.routes4_len = given.host.routes4_len ∧ clocked.routes6_len = given.host.routes6_len :=
      ⟨_, set_now_route_cache_eq mem given.host (callNow now), rfl, rfl, rfl, rfl⟩
    obtain ⟨_, table4, is4⟩ := read4
    obtain ⟨_, table6, is6⟩ := read6
    obtain ⟨_, passes, passed⟩ := set_now_pass_default table4 table6 timed notice.next_hop
    obtain ⟨s', ran, same, left⟩ :=
      ((inv.set_now timed).1.passed_default ⟨_, same4 ▸ table4, len4 ▸ is4⟩ ⟨_, same6 ▸ table6, len6 ▸ is6⟩
        (is4 ▸ is6 ▸ passed)).lower_progress
    refine ⟨s', by simp [timed, passes, ran], ⟨given.host.icmp, _, host ▸ timed, ?_⟩, ?_⟩
    · rw [same, is4, is6]; exact passed
    · rw [same]; exact left

end IpLayerTop
