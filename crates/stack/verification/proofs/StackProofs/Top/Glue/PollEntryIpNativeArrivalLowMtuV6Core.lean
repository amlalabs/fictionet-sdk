import StackProofs.Top.Glue.PollEntryIpNativeStepSettings
import StackProofs.Top.Glue.PollNativeIpAdmissionStack
import StackProofs.Top.Glue.PollEntryIpConfigNative
import IpLayer.Lemmas.V4.Refused
import IpLayer.Top.Routes.HeldAddress4
import IpLayer.Top.Admission.Class4
import IpLayer.Top.Routes.Select4
import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuRefuse
import StackProofs.Top.Glue.PollEntryIpNativeArrivalHighMtu
import StackProofs.Top.Glue.PollEntryIpNativeArrivalApply6
import StackProofs.Top.Glue.PollEntryIpNativePreparedEmit
import StackProofs.Top.Glue.PollEntryIpNativeRouted
import IpLayer.Top.LaterClock

/-! `IpNativeEvolvedInv.with_reasm_eq` and `native_leftOwed_of_set_now` follow a changed reassembly and a moved
clock. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble
open IpLayerV4 IpLayerV6 IpLayerFrontFitting
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)
open scoped Classical

set_option autoImplicit false

namespace StackGlue.Poll

abbrev IpHostLowV6 (im : IpMemory) :=
  Host im.M (Array Cidr4 4#usize) (Array Cidr6 4#usize)
    (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
    (Array reasm.Slot 4#usize) im.Reassembly im.Messages im.MessageBytes
    (Array PathMtu4 61#usize) (Array Pmtu6 61#usize)

abbrev IpReasmLowV6 (im : IpMemory) :=
  reasm.Reassembly im.M (Array Cidr4 4#usize) (Array Cidr6 4#usize)
    (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
    (Array reasm.Slot 4#usize) im.Reassembly im.Messages im.MessageBytes
    (Array PathMtu4 61#usize) (Array Pmtu6 61#usize)

section NativeArrivalLowMtuV6Core

variable {im : IpMemory}

/-! ## `IpNativeEvolvedInv` & `IpNativeEvolvedAt` utilities -/

/-- Update `s.reasm` and `q.reasm` inside `IpNativeEvolvedInv` when `count`,
`data_max`, and `holding` are preserved and every surviving entry keeps `sound`
and `v4Live`. -/
theorem IpNativeEvolvedInv.with_reasm_eq
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState im} {q : Whole.State}
    (hinv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    {rCfg : HostConfig}
    (r1 : IpReasmLowV6 im) (qr1 : List (Key × Reassembly))
    (hrinv : ReasmInv (ipMem im) rCfg r1 qr1)
    (hcnt : r1.count = s.reasm.count) (hdm : r1.data_max = s.reasm.data_max)
    (hhold : r1.holding = s.reasm.holding)
    (hsound : ∀ k r, (k, r) ∈ qr1 → IpLayerRuns.Sound r)
    (hv4 : ∀ src dst proto id r, (Key.v4 src dst proto id, r) ∈ qr1 → r.abandoned = false)
    (waits : State.taken { q with reasm := qr1 } ≤ q.slots) :
    IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 { s with reasm := r1 } { q with reasm := qr1 } :=
  .of_routed (routedInv_frame hinv.routed [.reasmMemory, .reasmSlots, .reasmEarliest] [.reasm]
    (by ip_frame_same [hcnt, hdm, hhold]) (by ip_frame_same) (by
      routed_frame_rest
      case reasm => exact ⟨rCfg, hrinv⟩
      case sound => exact hsound
      case v4Live => exact hv4
      case base.waits => exact waits)) hinv.six.held_assigned

/-- Preserve `LeftOwed` backward across a monotone `Host.set_now`. -/
theorem native_leftOwed_of_set_now
    {h0 h1 : IpHostLowV6 im} {now1 : U64}
    (hset : Host.set_now (ipMem im) h0 now1 = ok h1)
    (hlt : now1.val < U64.max)
    (hlo : LeftOwed (ipMem im) h1 now1) :
    LeftOwed (ipMem im) h0 now1 := by
  have hct : callNow now1 = now1 := UScalar.eq_of_val_eq (by rw [callNow_val]; omega)
  unfold Host.set_now at hset
  rw [call_time_eq, bind_ok, hct] at hset
  obtain ⟨moved, pick⟩ : ∃ moved : U64,
      (if now1 > h0.now then (ok now1 : Result U64) else ok h0.now) = ok moved := by
    split_ifs <;> exact ⟨_, rfl⟩
  have hmv := IpLayerHost.later_clock_val pick
  rw [pick, bind_ok] at hset
  have hfields : h1.pmtu6 = h0.pmtu6 ∧ h1.path_mtu_entries = h0.path_mtu_entries ∧ h1.has_pmtu6 = h0.has_pmtu6 ∧
      h1.icmp = h0.icmp ∧ h1.payload_max = h0.payload_max ∧ h1.config = h0.config ∧ h1.now = moved := by
    split_ifs at hset <;> (simp only [bind_ok] at hset; have := Result.ok_injective hset; subst this; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  obtain ⟨e, act, o, ic, h1e, h2e, h3e, h4e⟩ := hlo
  have hmax_eq : core.cmp.impls.OrdU64.max now1 h1.now = core.cmp.impls.OrdU64.max now1 h0.now := by
    apply UScalar.eq_of_val_eq; rw [hfields.2.2.2.2.2.2]; unfold core.cmp.impls.OrdU64.max
    split_ifs with hlt1 hlt2 <;> scalar_tac
  refine ⟨e, act, o, ic, by rw [← hfields.1]; exact h1e, ?_, ?_, h4e⟩
  · have : IpLayerPmtu.owedCount h1 = IpLayerPmtu.owedCount h0 := by
      unfold IpLayerPmtu.owedCount; rw [hfields.2.1, hfields.2.2.1]
    rw [← this]; exact h2e
  · rw [← hfields.2.2.2.1, ← hfields.2.2.2.2.1, ← hfields.2.2.2.2.2.1, ← hmax_eq]; exact h3e

end NativeArrivalLowMtuV6Core

#print axioms IpNativeEvolvedInv.with_reasm_eq
#print axioms native_leftOwed_of_set_now

end StackGlue.Poll
