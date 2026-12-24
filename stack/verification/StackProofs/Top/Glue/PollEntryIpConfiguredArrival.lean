import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedApply6
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedArriveV4

/-! Configured post-commit IP ingress and refusal refinement directly on
`IpEvolvedRel` against `ipEvolvedRfc` and `RfcFormIpReading.ipReading`:
- `IpEvolvedArriveReady` bundles the live static-route side conditions for
  packet ingress, together with `IpEvolvedArriveReady.of_empty_routes` proving
  every condition automatically when `r4 = [] ∧ r6 = []`;
- `ipEvolvedRel_arrive_v4` proves exact `IpEvolvedArrives` for an IPv4 packet
  (including reassembly, `HeldThen`, `refused`, and `LeftOwed` control-only
  drops) while preserving owed frames and arrival/answer records;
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
  plain6 := Or.inr rfl
  plain4 := Or.inr rfl

/-- Exact `IpEvolvedArrives` for an IPv4 packet `.Packet (.Ipv4 p link)` at
`IpEvolvedRel` under `IpEvolvedArriveReady`. -/
theorem ipEvolvedRel_arrive_v4
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (p : Slice U8) (link : fictionet_interface_packets.LinkCast)
    (atSt : IpEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (ready : IpEvolvedArriveReady c e4 r4 r6 s st now) :
    IpEvolvedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv4 p link)) :=
  ipEvolvedAt_arrive_v4 (plain4 := ready.plain4) now p link atSt
    ready.noStale4 ready.noRedir4 ready.noBcastTie4

/-- Unified transport refusal clause on `IpEvolvedAt` (both IPv4 and IPv6
datagrams and errors), unconditional across arbitrary live static routes
`r4`/`r6`. -/
theorem ipEvolvedRel_refused
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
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
#print axioms ipEvolvedRel_refused

end StackGlue.Poll
