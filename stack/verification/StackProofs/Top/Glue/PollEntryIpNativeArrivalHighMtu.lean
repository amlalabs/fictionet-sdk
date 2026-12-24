import StackProofs.Top.Glue.PollEntryIpConfiguredArrival
import StackProofs.Top.Glue.PollEntryIpNativeMinMtuAdmitted
import StackProofs.Top.Glue.PollEntryIpNativeHeader
import StackProofs.Top.Glue.PollEntryIpNativePrepare

/-! Additive high-MTU (`576..65535`) arrival and refusal adapters directly on
`IpNativeEvolvedRel` against `ipNativeEvolvedRfc`:
- `IpNativeEvolvedArrives` matches the exact `IpNativeAdmittedOperations.arrive`
  clause over `ipNativeEvolvedRfc` and `IpNativeEvolvedRel`;
- `ipNativeEvolvedRel_arrive_v4_of_ge_576` lifts an IPv4 packet's arrival onto
  `IpNativeEvolvedRel` while preserving `IpEvolvedArriveReady` for arbitrary
  live static routes `r4`/`r6`;
- `ipNativeEvolvedRel_refused_of_ge_576` lifts unified IPv4/IPv6 transport
  refusals unconditionally across arbitrary live static routes. -/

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

end NativeArrivalHighMtu

#print axioms IpNativeEvolvedAt.mtu_eq_base
#print axioms IpNativeEvolvedRel.mtu_eq_base
#print axioms liveRoutes4_eq_nil_iff_len_zero
#print axioms ipNativeEvolvedRel_eq_evolved_of_ge_576
#print axioms ipNativeEvolvedArrives_iff_evolved_of_ge_576
#print axioms ipNativeEvolvedRel_arrive_v4_of_ge_576
#print axioms ipNativeEvolvedRel_refused_of_ge_576

end StackGlue.Poll
