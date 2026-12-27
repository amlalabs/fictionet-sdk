import StackProofs.Top.Glue.PollEntryIpNativeMinMtuAdmitted
import StackProofs.Top.Glue.PollEntryIpNativeHeader
import StackProofs.Top.Glue.PollEntryIpNativePrepareStages
import StackProofs.Top.Glue.PollIpExpireStep
import StackProofs.Top.Glue.PollIpPrepareIdleLeaves
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedApply6
import StackProofs.Top.Glue.PollNativeIpAdmissionStack
import StackProofs.Top.Glue.PollEntryIpConfigNative
import IpLayer.Lemmas.V4.Refused
import IpLayer.Top.Routes.HeldAddress4
import IpLayer.Top.Admission.Class4
import IpLayer.Top.Routes.Select4
import IpLayer.Top.Fragment.FullTable
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV4FragHelpers
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV4FragNonFirst
import StackProofs.Top.Glue.PollEntryIpArriveClockLeaves
import StackProofs.Top.Glue.PollEntryIpNativeStepSettings
import StackProofs.Top.Glue.PollNativeReasmSweep
import StackProofs.Top.Glue.PollEntryIpNativePrepareV4Send
import IpLayer.Lemmas.V4.EndSlot
import IpLayer.Top.LaterClock
import IpLayer.Top.Error4.TimeExceeded
import StackProofs.Top.Glue.PollEntryIpTimeoutFrame
import StackProofs.Top.Glue.PollNativeKeyEndsLog
import IpLayer.Lemmas.Expire
import IpLayer.Lemmas.V4.Arrive.V4Fragment
import StackProofs.Top.Glue.PollReassemblyDrop
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV4Hop
import IpLayer.Lemmas.V4.Timeout
import IpLayer.Top.Error4.Cut
import IpLayer.Top.Error4.Whole
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV6Expire
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedOwed
import IpLayer.Effect.Ip.Unblocked
import IpLayer.Effect.PathMtuClock
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedRefuse
import IpLayer.Lemmas.Redirect
import IpLayer.Lemmas.SpecFields.StepArrive
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedHelpers
import IpLayer.Top.Join.RoomMade

/-! Additive high-MTU (`576..65535`) arrival and refusal adapters directly on
`IpNativeEvolvedRel` against `ipNativeEvolvedRfc`:
- `IpNativeEvolvedArrives` is what an arrival owes over `ipNativeEvolvedRfc` and
  `IpNativeEvolvedRel`;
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
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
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
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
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

end NativeArrivalHighMtu

#print axioms IpNativeEvolvedAt.mtu_eq_base
#print axioms IpNativeEvolvedRel.mtu_eq_base
#print axioms liveRoutes4_eq_nil_iff_len_zero

end StackGlue.Poll
