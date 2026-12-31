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

/-! Core low-MTU (`68..575`) IPv6 arrival primitives directly on
`IpNativeEvolvedInv` and `IpNativeEvolvedAt`:
- `v6_timed_out_eq_host_of_v6_len_zero` establishes that `v6.timed_out` is a silent
  no-op when `v6_len = 0#usize`;
- `IpNativeEvolvedInv.with_reasm_eq` and `native_leftOwed_of_set_now` follow a changed
  reassembly and a moved clock. -/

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

theorem v6_low_bind {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : Result β}
    (hx : x = ok a) (hf : f a = r) : (do let y ← x; f y) = r := by
  rw [hx, bind_ok, hf]

/-! ## Section 1: Silent low-MTU ICMPv6 error path -/

private theorem match_u8_58 {α : Type} (x : U8) (a b : α) :
    (match x with | UScalar.mk 58#8 => a | _ => b) = if x = 58#u8 then a else b := by
  cases x with | mk bv =>
    by_cases h : bv = 58#8
    · subst h; rfl
    · have hne : UScalar.mk (ty := .U8) bv ≠ 58#u8 := fun e => h (by injection e)
      simp [h, hne]

/-- Whenever `host.v6_len = 0#usize`, `v6.timed_out` on a gathering IPv6 slot
always returns `ok host` unchanged. -/
theorem v6_timed_out_eq_host_of_v6_len_zero
    {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s6 : Slice Cidr6)
    (gathered : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (atIdx : Usize) (now : U64)
    (has6 : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6 = ok s6)
    (hZero : host.v6_len = 0#usize)
    (hwf : ReasmWf mem gathered) (hat : atIdx.val < gathered.count.val)
    (ss : Slice reasm.Slot) (bs : Slice U8)
    (hss : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref gathered.slots = ok ss)
    (hbs : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref gathered.memory = ok bs)
    (hvl : atIdx.val < ss.val.length)
    (hgath : (ss.val[atIdx.val]'hvl).phase = .Gathering) :
    v6.timed_out mem host gathered atIdx now = ok host := by
  let sl := ss.val[atIdx.val]'hvl
  obtain ⟨hvl_s, hslot_ok⟩ := reasm_slot_spec mem gathered atIdx hwf hat ss hss
  have hsl_eq : ss.val[atIdx.val]'hvl_s = sl := rfl
  rw [hsl_eq] at hslot_ok
  have hnf : ∀ ss0, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref gathered.slots = ok ss0 →
      ∀ (h : atIdx.val < ss0.val.length), (ss0.val[atIdx.val]'h).phase ≠ .Free := by
    intro ss0 hss0 h0; rw [hss, Result.ok.injEq] at hss0; subst hss0
    change sl.phase ≠ .Free; rw [hgath]; intro hc; cases hc
  obtain ⟨hvl_u, unit, hunit_post⟩ := reasm_unit_spec mem gathered atIdx hwf hat hnf ss bs hss hbs
  have hsl_u : ss.val[atIdx.val]'hvl_u = sl := rfl
  have hunit_ok := hunit_post.ok_eq
  have hunit_len := hunit_post.len_eq
  rw [hsl_u] at hunit_len
  obtain ⟨w1, w0, hss', hbs', _, _, hswfs, _, _⟩ := hwf.memSlices
  rw [hss, Result.ok.injEq] at hss'; subst hss'
  rw [hbs, Result.ok.injEq] at hbs'; subst hbs'
  have hswf := hswfs atIdx.val hat
  have hne_free : sl.phase ≠ .Free := by rw [hgath]; intro hc; cases hc
  have hhz_le : sl.head.val + sl.zero.val ≤ unit.length := by
    have hz_le_reach : sl.zero.val ≤ sl.reach.val := hswf.zeroBound hne_free
    have htb : sl.total = reasm.UNKNOWN ∨ (sl.reach.val ≤ sl.total.val ∧ sl.total.val ≤ gathered.data_max.val) :=
      hswf.totalBound hne_free
    rcases htb with hu | ⟨hge, _⟩
    · rw [hu] at hunit_len; simp only [↓reduceIte] at hunit_len; omega
    · by_cases hu : sl.total = reasm.UNKNOWN
      · rw [hu] at hunit_len; simp only [↓reduceIte] at hunit_len; omega
      · rw [ite_eq_right hu] at hunit_len; omega
  have hhead_le : sl.head.val ≤ unit.length := by omega
  obtain ⟨inv, hinv_ok, _, _⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := sl.head } unit hhead_le)
  have hu_max : unit.length ≤ Usize.max := by scalar_tac
  obtain ⟨iSum, hiSum_ok, hiSum_v⟩ := ok_of_spec (Usize.add_spec (x := sl.head) (y := sl.zero) (by omega))
  obtain ⟨tail, htail_ok, _, _⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start := sl.head, «end» := iSum } unit
      (by show sl.head.val ≤ iSum.val; rw [hiSum_v]; omega) (by rw [hiSum_v]; exact hhz_le))
  obtain ⟨ou, hou_ok, _⟩ := ok_of_spec (Ipv6Upper.ipv6_upper_skipping_ah tail sl.next 0#usize (tail.length + 1) (by omega))
  have hrep := v6_report_eq_host_of_v6_len_zero mem host s6 now sl.cast
    (Array.make 3#usize [inv, Array.to_slice sl.zero_quote, tail])
    { error := .V6TimeExceeded 1#u8, group := false, timeout := true } has6 hZero
  unfold v6.timed_out
  refine v6_low_bind hslot_ok (v6_low_bind hunit_ok (v6_low_bind hinv_ok (v6_low_bind hiSum_ok
    (v6_low_bind htail_ok (v6_low_bind hou_ok ?_)))))
  cases ou with
  | none => simp only [lift, bind_ok]; exact hrep
  | some p1 =>
    rcases p1 with ⟨i1, upper⟩
    refine (match_u8_58 i1 _ _).trans ?_
    by_cases h58 : i1 = 58#u8
    · simp only [h58, ↓reduceIte]
      by_cases hlt : upper < Slice.len tail
      · simp only [hlt, ↓reduceIte]
        have hlt_v : upper.val < tail.length := by scalar_tac
        obtain ⟨b, hb_ok, _⟩ := ok_of_spec (Slice.index_usize_spec tail upper hlt_v)
        refine v6_low_bind hb_ok ?_
        split_ifs
        · rfl
        · simp only [lift, bind_ok]; exact hrep
      · simp only [hlt, ↓reduceIte, lift, bind_ok]; exact hrep
    · simp only [h58, ↓reduceIte, lift, bind_ok]; exact hrep

/-! ## Section 2: `IpNativeEvolvedInv` & `IpNativeEvolvedAt` utilities -/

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

#print axioms v6_timed_out_eq_host_of_v6_len_zero
#print axioms IpNativeEvolvedInv.with_reasm_eq
#print axioms native_leftOwed_of_set_now

end StackGlue.Poll
