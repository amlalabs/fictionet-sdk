import StackProofs.Top.Glue.PollEntryIpNativeExpire
import StackProofs.Top.Glue.PollEntryIpConfiguredArrival
import StackProofs.Top.Glue.PollEntryIpNativeMinMtuAdmitted
import StackProofs.Top.Glue.PollEntryIpNativeHeader
import StackProofs.Top.Glue.PollEntryIpNativePrepare

/-! Additive high-MTU (`576..65535`) arrival and refusal adapters directly on
`IpNativeEvolvedRel` against `ipNativeEvolvedRfc`:
- `IpNativeEvolvedArrives` matches the exact `IpNativeAdmittedOperations.arrive`
  clause over `ipNativeEvolvedRfc` and `IpNativeEvolvedRel`;
- `ipNativeEvolvedRel_arrive_v4_of_ge_576`, `ipNativeEvolvedRel_arrive_v6_of_ge_576`,
  `ipNativeEvolvedRel_arrive_ordinary_of_ge_576`, and
  `ipNativeEvolvedRel_arrive_of_ge_576` lift full configured packet and notice
  ingress onto `IpNativeEvolvedRel` while preserving `IpEvolvedArriveReady` for
  arbitrary live static routes `r4`/`r6`;
- `ipNativeEvolvedRel_arrive_ordinary_of_ge_576_empty_routes` and
  `ipNativeEvolvedRel_arrive_of_ge_576_empty_routes` discharge
  `IpEvolvedArriveReady` directly when `liveRoutes4 s = []` and
  `liveRoutes6 s = []`;
- `ipNativeEvolvedRel_refused_of_ge_576` lifts unified IPv4/IPv6 transport
  refusals unconditionally across arbitrary live static routes;
- `ipNativeAdmittedOperations_of_ge_576_empty_routes` and
  `ipNativeEvolvedRel_admittedClockSpec_of_ge_576_empty_routes` assemble the
  complete `IpNativeAdmittedOperations` and `IpAdmittedClockSpec` on
  `576..65535` empty-route states by wiring arrival, header, and prepare. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams (IpSend)
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble
open IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackDriven.Prepare (ipTakes)
open scoped Classical

set_option autoImplicit false

namespace StackGlue.Poll

section NativeArrivalHighMtu

variable {R MB : Usize}

/-- Exact arrival clause matching `IpNativeAdmittedOperations.arrive` over
`ipNativeEvolvedRfc` and `IpNativeEvolvedRel`, including `Hands`, `HeldThen`,
`refused`, `LeftOwed` control-only drops, `r.At`, and `OnTime`. -/
def IpNativeEvolvedArrives
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : StartSix) (ctor : Whole.State → Prop)
    (s : StackDriven.IpState R MB) (l : List IpEvolvedEv) (h : List IpEv)
    (now : U64) (b : fictionet_interface_packets.ToIp (Slice U8)) : Prop :=
  let m := ipTakes R MB
  let r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
  let Rel := IpNativeEvolvedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor
  ∃ a s', m.arrive s now b = ok (a, s') ∧ Hands RfcFormIpReading.ipBack b a ∧
    ((∃ es, (a ≠ .Held → Rel s' (l ++ es) (h ++ .below b :: answer a)) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧
      (a = .Held → HeldThen m r RfcFormIpReading.ipBackUp Rel s' (l ++ es) (h ++ [.below b]) now) ∧
      ∀ u, a = .Up u → ∀ why, RfcFormIpReading.ipBackUp why u →
        ∃ s'' es', m.refused s' now why = ok s'' ∧
          Rel s'' (l ++ es ++ es') (h ++ .below b :: answer a ++ [.above (.refusal why)]) ∧
          r.At (r.clock (l ++ es) now) es' ∧
          OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∨
     (a = .Done ∧ (OwesPrepare m s now ∨ HeldBack m s now) ∧
      ∃ es, r.controlOnly (l ++ es) (RfcFormIpReading.ipReading.below (downs h) (.record b)) ∧
        Rel s' (l ++ es) (h ++ [.offered b]) ∧
        r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now)))

theorem IpNativeEvolvedAt.mtu_eq_base
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st) :
    s.host.config.mtu = c₀.mtu := by
  rw [atSt.inv.cfgEq, atSt.cfgBase]

theorem IpNativeEvolvedRel.mtu_eq_base
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (rel : IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h) :
    s.host.config.mtu = c₀.mtu := by
  obtain ⟨_, _, _, _, _, _, atSt⟩ := rel
  exact atSt.mtu_eq_base

theorem liveRoutes4_eq_nil_iff_len_zero
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q) :
    liveRoutes4 s = [] ↔ s.host.routes4_len = 0#usize := by
  have hlen : (liveRoutes4 s).length = s.host.routes4_len.val := by
    unfold liveRoutes4
    rw [List.length_take]
    have h8 : s.host.routes4.val.length = 8 := by simp
    have hle := hinv.routes4Len
    omega
  constructor
  · intro hnil
    have hz : s.host.routes4_len.val = 0 := by rw [← hlen, hnil]; rfl
    exact UScalar.eq_of_val_eq hz
  · intro hz
    apply List.eq_nil_of_length_eq_zero
    rw [hlen, hz]; rfl

/-- Functional equality between `IpNativeEvolvedRel` and `IpEvolvedRel` when
`576 ≤ c₀.mtu.val`. -/
theorem ipNativeEvolvedRel_eq_evolved_of_ge_576
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    (h576 : 576 ≤ c₀.mtu.val) :
    IpNativeEvolvedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor =
      IpEvolvedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor := by
  funext s l h
  exact propext (IpNativeEvolvedRel.iff_strict_of_ge_576 h576)

/-- Exact equivalence between `IpNativeEvolvedArrives` and `IpEvolvedArrives`
whenever `576 ≤ c₀.mtu.val`, preserving `HeldThen`, `refused`, `controlOnly`,
`r.At`, and `OnTime` verbatim. -/
theorem ipNativeEvolvedArrives_iff_evolved_of_ge_576
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    {now : U64} {b : fictionet_interface_packets.ToIp (Slice U8)}
    (h576 : 576 ≤ c₀.mtu.val) :
    IpNativeEvolvedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now b ↔
      IpEvolvedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now b := by
  unfold IpNativeEvolvedArrives IpEvolvedArrives
  rw [ipNativeEvolvedRfc_eq_evolved,
      ipNativeEvolvedRel_eq_evolved_of_ge_576 h576]

/-- High-MTU (`576..65535`) IPv4 packet arrival on `IpNativeEvolvedAt`,
preserving `IpEvolvedArriveReady` for arbitrary live static routes `r4`/`r6`. -/
theorem ipNativeEvolvedRel_arrive_v4_of_ge_576
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (p : Slice U8) (link : fictionet_interface_packets.LinkCast)
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (h576 : 576 ≤ c₀.mtu.val)
    (ready : IpEvolvedArriveReady c e4 r4 r6 s st now) :
    IpNativeEvolvedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv4 p link)) :=
  (ipNativeEvolvedArrives_iff_evolved_of_ge_576 h576).2
    (ipEvolvedRel_arrive_v4 now p link (atSt.toEvolved (Or.inl h576)) ready)

/-- High-MTU (`576..65535`) IPv6 packet arrival on `IpNativeEvolvedAt`,
preserving `IpEvolvedArriveReady` for arbitrary live static routes `r4`/`r6`. -/
theorem ipNativeEvolvedRel_arrive_v6_of_ge_576
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (p : Slice U8) (mc : Bool)
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (h576 : 576 ≤ c₀.mtu.val)
    (ready : IpEvolvedArriveReady c e4 r4 r6 s st now) :
    IpNativeEvolvedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv6 p mc)) :=
  (ipNativeEvolvedArrives_iff_evolved_of_ge_576 h576).2
    (ipEvolvedRel_arrive_v6 now p mc (atSt.toEvolved (Or.inl h576)) ready)

/-- High-MTU (`576..65535`) ordinary (non-reconfiguring) arrival on
`IpNativeEvolvedAt`, preserving `IpEvolvedArriveReady` and requiring no
`SixFitBounds`. -/
theorem ipNativeEvolvedRel_arrive_ordinary_of_ge_576
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (b : fictionet_interface_packets.ToIp (Slice U8))
    (hOrd : OrdinaryToIp b)
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (h576 : 576 ≤ c₀.mtu.val)
    (ready : IpEvolvedArriveReady c e4 r4 r6 s st now) :
    IpNativeEvolvedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now b :=
  (ipNativeEvolvedArrives_iff_evolved_of_ge_576 h576).2
    (ipEvolvedRel_arrive_ordinary now b hOrd (atSt.toEvolved (Or.inl h576)) ready)

/-- Complete high-MTU (`576..65535`) arrival clause over every
`fictionet_interface_packets.ToIp (Slice U8)` on `IpNativeEvolvedAt`,
preserving `IpEvolvedArriveReady` for arbitrary live static routes `r4`/`r6`. -/
theorem ipNativeEvolvedRel_arrive_of_ge_576
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (b : fictionet_interface_packets.ToIp (Slice U8))
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (h576 : 576 ≤ c₀.mtu.val)
    (ready : IpEvolvedArriveReady c e4 r4 r6 s st now)
    (hFit : (match b with | .Parameters _ | .Address _ => SixFitBounds s | _ => True)) :
    IpNativeEvolvedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now b :=
  (ipNativeEvolvedArrives_iff_evolved_of_ge_576 h576).2
    (ipEvolvedRel_arrive now b (atSt.toEvolved (Or.inl h576)) ready hFit)

/-- Unified high-MTU (`576..65535`) transport refusal clause on
`IpNativeEvolvedAt` (both IPv4 and IPv6 datagrams and errors), unconditional
across arbitrary live static routes `r4`/`r6`. -/
theorem ipNativeEvolvedRel_refused_of_ge_576
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64)
    (u : fictionet_interface_datagrams.Up
      (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8)))
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (h576 : 576 ≤ c₀.mtu.val)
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
      (ipTakes R MB).refused s now why = ok s'' ∧
      IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s'' (l ++ es') (h ++ [.above (.refusal why)]) ∧
      (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).At ((ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).clock l now) es' ∧
      OnTime (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) l es'
        ((ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).clock l now)
        ((ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).clock l now) := by
  rw [ipNativeEvolvedRfc_eq_evolved,
      ipNativeEvolvedRel_eq_evolved_of_ge_576 h576]
  exact ipEvolvedRel_refused (plain4 := plain4) now u (atSt.toEvolved (Or.inl h576)) hver herr_now hupward why hbu

/-- Empty-route corollary for ordinary arrivals on `IpNativeEvolvedRel` across
`576..65535`: discharges `IpEvolvedArriveReady` directly via
`IpEvolvedArriveReady.of_empty_routes` and requires no `SixFitBounds`. -/
theorem ipNativeEvolvedRel_arrive_ordinary_of_ge_576_empty_routes
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (now : U64) (b : fictionet_interface_packets.ToIp (Slice U8))
    (hOrd : OrdinaryToIp b)
    (rel : IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h)
    (h576 : 576 ≤ s.host.config.mtu.val)
    (hEmpty4 : liveRoutes4 s = []) (hEmpty6 : liveRoutes6 s = []) :
    IpNativeEvolvedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now b := by
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
  have h576Base : 576 ≤ c₀.mtu.val := by rw [← atSt.mtu_eq_base]; exact h576
  have hr4 : r4 = [] := atSt.inv.routes4Take.symm.trans hEmpty4
  have hr6 : r6 = [] := atSt.inv.routes6Take.symm.trans hEmpty6
  subst hr4; subst hr6
  exact ipNativeEvolvedRel_arrive_ordinary_of_ge_576 now b hOrd atSt h576Base
    IpEvolvedArriveReady.of_empty_routes

/-- Empty-route corollary for all `ToIp` arrivals on `IpNativeEvolvedRel` across
`576..65535`: discharges `IpEvolvedArriveReady` directly via
`IpEvolvedArriveReady.of_empty_routes`. -/
theorem ipNativeEvolvedRel_arrive_of_ge_576_empty_routes
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (now : U64) (b : fictionet_interface_packets.ToIp (Slice U8))
    (rel : IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s l h)
    (h576 : 576 ≤ s.host.config.mtu.val)
    (hEmpty4 : liveRoutes4 s = []) (hEmpty6 : liveRoutes6 s = [])
    (hFit : (match b with | .Parameters _ | .Address _ => SixFitBounds s | _ => True)) :
    IpNativeEvolvedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now b := by
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
  have h576Base : 576 ≤ c₀.mtu.val := by rw [← atSt.mtu_eq_base]; exact h576
  have hr4 : r4 = [] := atSt.inv.routes4Take.symm.trans hEmpty4
  have hr6 : r6 = [] := atSt.inv.routes6Take.symm.trans hEmpty6
  subst hr4; subst hr6
  exact ipNativeEvolvedRel_arrive_of_ge_576 now b atSt h576Base
    IpEvolvedArriveReady.of_empty_routes hFit

/-- Exact remaining live-route and IPv6-capacity obligations needed to assemble
`IpNativeAdmittedOperations` on `576..65535` over general `IpNativeEvolvedRel`
states: empty-route fitting states discharge all three fields directly. -/
structure IpNativeHighMtuLiveRouteObligations (R MB : Usize)
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : StartSix) (ctor : Whole.State → Prop) : Prop where
  arriveReady : ∀ {c e4 e6 r4 r6 s l h st} (now : U64),
    IpNativeEvolvedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st →
    s.host.now.val ≤ callTime now →
    IpEvolvedArriveReady c e4 r4 r6 s st now
  sixFit : ∀ {s l h},
    IpNativeEvolvedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h →
    SixFitBounds s
  headerStatic : ∀ {s l h} (rq : IpSend U32 Unit),
    IpNativeEvolvedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h →
    IpNativeStaticHeaderRouteObligation c₀ e4₀ g4 g6 six₀ ctor s l h rq
  prepareClean : ∀ {c e4 e6 r4 r6 s l h st},
    IpNativeEvolvedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st →
    IpNativeStaticRoutes4Clean e4 r4 s st.q.paths

/-- General high-MTU (`576..65535`) assembly of `IpNativeAdmittedOperations`,
wiring `ipNativeEvolvedRel_arrive_of_ge_576`, `ipNativeEvolvedRel_header_of_static_obligation`,
and `ipNativeEvolvedCleanRel_prepare_spec`. -/
theorem ipNativeAdmittedOperations_of_ge_576
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : StartSix) (ctor : Whole.State → Prop)
    (h576 : 576 ≤ c₀.mtu.val)
    (obs : IpNativeHighMtuLiveRouteObligations R MB c₀ e4₀ g4 g6 six₀ ctor) :
    IpNativeAdmittedOperations R MB c₀ e4₀ g4 g6 six₀ ctor where
  expire := fun {s l h} now rel hClk => by
    obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
    obtain ⟨s', es, ran, after⟩ := ipNativeEvolvedCleanRel_expire now
      (by rw [atSt.inv.cfgEq, atSt.inv.routes4Take]; exact (obs.arriveReady now atSt hClk).plain4)
      ⟨c, e4, e6, r4, r6, st, atSt, obs.prepareClean atSt⟩ hClk
    exact ⟨s', es, ran, after.toNative⟩
  arrive := fun {s l h} now b rel hClk => by
    obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
    have hFit : match b with | .Parameters _ | .Address _ => SixFitBounds s | _ => True := by
      cases b <;> first | trivial | exact obs.sixFit ⟨c, e4, e6, r4, r6, st, atSt⟩
    exact ipNativeEvolvedRel_arrive_of_ge_576 now b atSt h576 (obs.arriveReady now atSt hClk) hFit
  header := fun rq rel =>
    ipNativeEvolvedRel_header_of_static_obligation rq rel (obs.headerStatic rq rel)
  prepare := fun {s l h} now rel hClk => by
    obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
    obtain ⟨o, s', es, hprep, hclean', hAt, hSome, hNone⟩ :=
      ipNativeEvolvedCleanRel_prepare_spec (plain4 := by
        rw [atSt.inv.cfgEq, atSt.inv.routes4Take]; exact (obs.arriveReady now atSt hClk).plain4) now ⟨c, e4, e6, r4, r6, st, atSt, obs.prepareClean atSt⟩ hClk
    exact ⟨o, s', es, hprep, hclean'.toNative, hAt, hSome, hNone⟩

/-- Empty-route high-MTU (`576..65535`) assembly of `IpNativeAdmittedOperations`,
discharging `IpEvolvedArriveReady`, `IpNativeStaticHeaderRouteObligation`, and
`IpNativeStaticRoutes4Clean` directly from `liveRoutes4 s = [] ∧ liveRoutes6 s = []`
and `SixFitBounds s`. -/
theorem ipNativeAdmittedOperations_of_ge_576_empty_routes
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : StartSix) (ctor : Whole.State → Prop)
    (h576 : 576 ≤ c₀.mtu.val)
    (hEmpty : ∀ {s l h}, IpNativeEvolvedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h →
      liveRoutes4 s = [] ∧ liveRoutes6 s = [] ∧ SixFitBounds s) :
    IpNativeAdmittedOperations R MB c₀ e4₀ g4 g6 six₀ ctor where
  expire := fun {s l h} now rel hClk => by
    obtain ⟨h4, _, _⟩ := hEmpty rel
    obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
    exact ipNativeEvolvedRel_expire_of_routes4_empty now ⟨c, e4, e6, r4, r6, st, atSt⟩ hClk
      ((liveRoutes4_eq_nil_iff_len_zero atSt.inv).1 h4)
  arrive := fun {s l h} now b rel _ => by
    obtain ⟨h4, h6, hFitAll⟩ := hEmpty rel
    have hMtu : 576 ≤ s.host.config.mtu.val := by rw [rel.mtu_eq_base]; exact h576
    have hFit : match b with | .Parameters _ | .Address _ => SixFitBounds s | _ => True := by
      cases b with
      | Parameters _ | Address _ => exact hFitAll
      | Packet _ | Unreachable _ => trivial
    exact ipNativeEvolvedRel_arrive_of_ge_576_empty_routes now b rel hMtu h4 h6 hFit
  header := fun rq rel => by
    obtain ⟨h4, h6, _⟩ := hEmpty rel
    exact ipNativeEvolvedRel_header_of_empty_routes rq rel h4 h6
  prepare := fun {s l h} now rel hClk => by
    obtain ⟨h4, _, _⟩ := hEmpty rel
    obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
    have hr4Len : s.host.routes4_len = 0#usize := (liveRoutes4_eq_nil_iff_len_zero atSt.inv).1 h4
    exact ipNativeEvolvedRel_prepare_spec_of_routes4_empty now ⟨c, e4, e6, r4, r6, st, atSt⟩ hClk hr4Len

/-- Immediate `IpAdmittedClockSpec` instantiation on `576..65535` empty-route
states via `ipNativeEvolvedRel_admittedClockSpec`. -/
theorem ipNativeEvolvedRel_admittedClockSpec_of_ge_576_empty_routes
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : StartSix) (ctor : Whole.State → Prop)
    (h576 : 576 ≤ c₀.mtu.val)
    (hEmpty : ∀ {s l h}, IpNativeEvolvedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h →
      liveRoutes4 s = [] ∧ liveRoutes6 s = [] ∧ SixFitBounds s) :
    IpAdmittedClockSpec R MB (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading
      RfcFormIpReading.ipMaxPacketLen RfcFormIpReading.ipBack RfcFormIpReading.ipBackUp
      (IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor)
      (fun rq n => n = rq.payload.val) (fun rd n => n = rd.bytes.val) true none :=
  ipNativeEvolvedRel_admittedClockSpec c₀ e4₀ g4 g6 six₀ ctor
    (ipNativeAdmittedOperations_of_ge_576_empty_routes c₀ e4₀ g4 g6 six₀ ctor h576 hEmpty)

end NativeArrivalHighMtu

#print axioms IpNativeEvolvedAt.mtu_eq_base
#print axioms IpNativeEvolvedRel.mtu_eq_base
#print axioms liveRoutes4_eq_nil_iff_len_zero
#print axioms ipNativeEvolvedRel_eq_evolved_of_ge_576
#print axioms ipNativeEvolvedArrives_iff_evolved_of_ge_576
#print axioms ipNativeEvolvedRel_arrive_v4_of_ge_576
#print axioms ipNativeEvolvedRel_arrive_v6_of_ge_576
#print axioms ipNativeEvolvedRel_arrive_ordinary_of_ge_576
#print axioms ipNativeEvolvedRel_arrive_of_ge_576
#print axioms ipNativeEvolvedRel_refused_of_ge_576
#print axioms ipNativeEvolvedRel_arrive_ordinary_of_ge_576_empty_routes
#print axioms ipNativeEvolvedRel_arrive_of_ge_576_empty_routes
#print axioms ipNativeAdmittedOperations_of_ge_576
#print axioms ipNativeAdmittedOperations_of_ge_576_empty_routes
#print axioms ipNativeEvolvedRel_admittedClockSpec_of_ge_576_empty_routes

end StackGlue.Poll
