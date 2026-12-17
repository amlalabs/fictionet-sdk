import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedNotices
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedArriveV6

/-! Configured post-commit IP ingress and refusal refinement directly on
`IpEvolvedRel` against `ipEvolvedRfc` and `RfcFormIpReading.ipReading`:
- `IpEvolvedArriveReady` bundles the live static-route side conditions for
  packet ingress, together with `IpEvolvedArriveReady.of_empty_routes` proving
  every condition automatically when `r4 = [] ∧ r6 = []`;
- `ipEvolvedRel_arrive_v4` and `ipEvolvedRel_arrive_v6` prove exact
  `IpEvolvedArrives` (including reassembly, `HeldThen`, `refused`, and
  `LeftOwed` control-only drops) while preserving retained legacy IPv4
  reassemblies, owed frames, and arrival/answer records;
- `ipEvolvedRel_arrive_ordinary` proves `IpEvolvedArrives` for all
  non-reconfiguring arrivals (`.Packet (.Ipv4 ...)`, `.Packet (.Ipv6 ...)`,
  `.Packet (.Failure ...)`, `.Unreachable ...`) without requiring
  `SixFitBounds`;
- `ipEvolvedRel_arrive` proves complete `IpEvolvedArrives` over every
  `fictionet_interface_packets.ToIp (Slice U8)`;
- `ipEvolvedRel_refused` provides the unified unconditional refusal clause for
  both IPv4 and IPv6 datagrams and errors across arbitrary live static routes. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble
open IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open scoped Classical

set_option autoImplicit false

namespace StackGlue.Poll

section EvolvedArrivalTop

variable {R MB : Usize}

/-- Live-route readiness conditions for packet arrival at a post-commit evolved
state `atSt` and clock `now`. Every field holds automatically when
`r4 = [] ∧ r6 = []` (see `IpEvolvedArriveReady.of_empty_routes`). -/
structure IpEvolvedArriveReady
    (c : Config) (e4 : List Cidr4) (r4 : List routes.Route4) (r6 : List routes.Route6)
    (s : StackDriven.IpState R MB) (st : IpEvolvedState) (now : U64) : Prop where
  noStale4 : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) st.q.paths
  redirGw4 : r4 = [] ∨ (c.gateway4 ≠ 0#u32 ∧ bcastHop4 e4 c.gateway4 = false)
  noRedir4 : r4 = [] ∨ s.host.redirect4_set = false
  noBcastTie4 : Routes4NoBcastTie e4 r4
  monoRoutes : (r4 = [] ∧ r6 = []) ∨ s.host.now.val ≤ (callNow now).val
  /-- No IPv6 address is only taken in. -/
  plain6 : c.any_ip = false ∨ r6 = []
  /-- No IPv4 address is only taken in. -/
  plain4 : c.any_ip = false ∨ r4 = []

/-- When no live static routes are installed (`r4 = [] ∧ r6 = []`),
`IpEvolvedArriveReady` holds unconditionally. -/
theorem IpEvolvedArriveReady.of_empty_routes
    {c : Config} {e4 : List Cidr4} {s : StackDriven.IpState R MB}
    {st : IpEvolvedState} {now : U64} :
    IpEvolvedArriveReady c e4 [] [] s st now where
  noStale4 := Or.inl rfl
  redirGw4 := Or.inl rfl
  noRedir4 := Or.inl rfl
  noBcastTie4 := routes4NoBcastTie_nil e4
  monoRoutes := Or.inl ⟨rfl, rfl⟩
  plain6 := Or.inr rfl
  plain4 := Or.inr rfl

/-- Exact `IpEvolvedArrives` for an IPv4 packet `.Packet (.Ipv4 p link)` at
`IpEvolvedRel` under `IpEvolvedArriveReady`. -/
theorem ipEvolvedRel_arrive_v4
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (p : Slice U8) (link : fictionet_interface_packets.LinkCast)
    (atSt : IpEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (ready : IpEvolvedArriveReady c e4 r4 r6 s st now) :
    IpEvolvedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv4 p link)) :=
  ipEvolvedAt_arrive_v4 (plain4 := ready.plain4) now p link atSt
    ready.noStale4 ready.noRedir4 ready.noBcastTie4 ready.monoRoutes

/-- Exact `IpEvolvedArrives` for an IPv6 packet `.Packet (.Ipv6 p mc)` at
`IpEvolvedRel` under `IpEvolvedArriveReady`. -/
theorem ipEvolvedRel_arrive_v6
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (p : Slice U8) (mc : Bool)
    (atSt : IpEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (ready : IpEvolvedArriveReady c e4 r4 r6 s st now) :
    IpEvolvedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv6 p mc)) :=
  ipEvolvedAt_arrive_v6 (plain4 := ready.plain4) now p mc atSt ready.noStale4 ready.noBcastTie4 ready.monoRoutes ready.plain6

/-- Predicate selecting ordinary (non-reconfiguring) arrivals: IPv4 packets,
IPv6 packets, link failure notices, and link unreachable notices. -/
def OrdinaryToIp : fictionet_interface_packets.ToIp (Slice U8) → Prop
  | .Packet _ => True
  | .Unreachable _ => True
  | .Parameters _ => False
  | .Address _ => False

/-- Exact `IpEvolvedArrives` for every ordinary (non-reconfiguring) arrival,
requiring no `SixFitBounds` capacity precondition. -/
theorem ipEvolvedRel_arrive_ordinary
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (b : fictionet_interface_packets.ToIp (Slice U8))
    (hOrd : OrdinaryToIp b)
    (atSt : IpEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (ready : IpEvolvedArriveReady c e4 r4 r6 s st now) :
    IpEvolvedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now b := by
  cases b with
  | Packet pkt =>
    cases pkt with
    | Ipv4 p link => exact ipEvolvedRel_arrive_v4 now p link atSt ready
    | Ipv6 p mc => exact ipEvolvedRel_arrive_v6 now p mc atSt ready
    | Failure f => exact ipEvolvedRel_notice_failure now f ⟨c, e4, e6, r4, r6, st, atSt⟩
  | Unreachable u_ => exact ipEvolvedRel_notice_unreachable now u_ ⟨c, e4, e6, r4, r6, st, atSt⟩
  | Parameters _ => exact False.elim hOrd
  | Address _ => exact False.elim hOrd

/-- Complete `MeetsRfc.arrive` clause (`IpEvolvedArrives`) over all
`fictionet_interface_packets.ToIp (Slice U8)` on `IpEvolvedRel` against
`ipEvolvedRfc`, combining ordinary packet/notice arrivals with reconfiguring
IPv6 parameter and address notices. -/
theorem ipEvolvedRel_arrive
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (b : fictionet_interface_packets.ToIp (Slice U8))
    (atSt : IpEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (ready : IpEvolvedArriveReady c e4 r4 r6 s st now)
    (hFit : (match b with | .Parameters _ | .Address _ => SixFitBounds s | _ => True)) :
    IpEvolvedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now b := by
  cases b with
  | Packet pkt => exact ipEvolvedRel_arrive_ordinary now (.Packet pkt) trivial atSt ready
  | Unreachable u_ => exact ipEvolvedRel_arrive_ordinary now (.Unreachable u_) trivial atSt ready
  | Parameters p_ => exact ipEvolvedRel_notice_parameters now p_ (fun _ => hFit) ⟨c, e4, e6, r4, r6, st, atSt⟩
  | Address r_ => exact ipEvolvedRel_notice_address now r_ hFit ⟨c, e4, e6, r4, r6, st, atSt⟩

/-- Unified transport refusal clause on `IpEvolvedAt` (both IPv4 and IPv6
datagrams and errors), unconditional across arbitrary live static routes
`r4`/`r6`. -/
theorem ipEvolvedRel_refused
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64)
    (u : fictionet_interface_datagrams.Up
      (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8)))
    (atSt : IpEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (hver :
      (∀ pr d, u = .Upward (.Transport pr d) → 0 < d.packet.length ∧ byteAt (wire d.packet.val) 0 / 16 = 4) ∨
      (∀ pr d, u = .Upward (.Transport pr d) →
        (∃ pr0 pos0, Accepted6 (hostOf c e4 e6 st.groups4 st.groups6) (wire d.packet.val) pr0 pos0) ∧
        limit6 (wire d.packet.val) ≤ U32.max))
    (herr_now : ∀ pr er, u = .Upward (.Error pr er) → min now.val (U64.max - 1) ≤ s.host.now.val)
    (hupward : ∃ up, u = .Upward up)
    (why : fictionet_core.layer.PairRefusal
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      (fictionet_interface_datagrams.PortUnreachable
        (fictionet_interface_datagrams.Datagram (Slice U8))))
    (hbu : RfcFormIpReading.ipBackUp why u)
    (plain4 : c.any_ip = false ∨ r4 = []) :
    ∃ s'' es',
      (StackDriven.Prepare.ipTakes R MB).refused s now why = ok s'' ∧
      IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s'' (l ++ es') (h ++ [.above (.refusal why)]) ∧
      (ipEvolvedRfc c₀ e4₀ g4 g6 six₀).At ((ipEvolvedRfc c₀ e4₀ g4 g6 six₀).clock l now) es' ∧
      Machines.Calls.OnTime (ipEvolvedRfc c₀ e4₀ g4 g6 six₀) l es'
        ((ipEvolvedRfc c₀ e4₀ g4 g6 six₀).clock l now)
        ((ipEvolvedRfc c₀ e4₀ g4 g6 six₀).clock l now) := by
  rcases hver with hv4 | htr6
  · exact ipEvolvedRel_refused_v4 (plain4 := plain4) now u atSt hv4 herr_now hupward why hbu
  · exact ipEvolvedRel_refused_v6 now u atSt htr6 herr_now hupward why hbu

end EvolvedArrivalTop

#print axioms IpEvolvedArriveReady.of_empty_routes
#print axioms ipEvolvedRel_arrive_v4
#print axioms ipEvolvedRel_arrive_v6
#print axioms ipEvolvedRel_arrive_ordinary
#print axioms ipEvolvedRel_arrive
#print axioms ipEvolvedRel_refused

end StackGlue.Poll
