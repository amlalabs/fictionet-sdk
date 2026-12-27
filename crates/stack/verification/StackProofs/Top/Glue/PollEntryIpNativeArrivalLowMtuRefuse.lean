import StackProofs.Top.Glue.PollEntryIpNativeArrivalNotices
import StackProofs.Top.Glue.PollEntryIpNativeMinMtuOps

/-! Low-MTU (`68..575`) native structural invariants on `IpNativeEvolvedInv`:
- `RoutedConfigOk.e6_nil_of_lt_1280`, `IpNativeEvolvedInv.e6_nil_and_v6_len_zero_of_lt_1280`,
  `IpNativeEvolvedInv.data_max_ge_556`, and `RoutedConfigOk.liftConfigOk_576`
  capture the exact low-MTU structural facts without weakening `ConfigOk`;
- `v6_own6_false_of_v6_len_zero` and `v6_report_eq_host_of_v6_len_zero`: without an IPv6 address
  no ICMPv6 error goes. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble
open IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)
open scoped Classical

set_option autoImplicit false

namespace StackGlue.Poll

section NativeArrivalLowMtuRefuse

variable {R MB : Usize}

private theorem low_refuse_bind {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : Result β}
    (hx : x = ok a) (hf : f a = r) : (do let y ← x; f y) = r := by
  rw [hx, bind_ok, hf]

/-! ## Section 1: Low-MTU structural invariants (`68 ≤ c.mtu.val < 576`) -/

/-- Whenever `c.mtu.val < 1280`, `RoutedConfigOk` forces `e6.held = []`. -/
theorem _root_.IpLayerTop.RoutedConfigOk.e6_nil_of_lt_1280
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    (h : RoutedConfigOk c e4 e6 g4 g6) (hlt : c.mtu.val < 1280) :
    e6.held = [] := by
  have hge := h.mtu_ge
  by_cases he : e6.held = []
  · exact he
  · simp only [he, ↓reduceIte] at hge; omega

/-- Whenever `c.mtu.val < 1280`, `IpNativeEvolvedInv` forces both `e6.held = []` and
`s.host.v6_len = 0#usize`. -/
theorem IpNativeEvolvedInv.e6_nil_and_v6_len_zero_of_lt_1280
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (h : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q) (hlt : c.mtu.val < 1280) :
    e6.held = [] ∧ s.host.v6_len = 0#usize := by
  have he6 : e6.held = [] := h.cfgOk.e6_nil_of_lt_1280 hlt
  obtain ⟨s6, _, hle, heq⟩ := h.addr6
  have hlen : s.host.v6_len.val = 0 := by
    have h1 := congrArg List.length heq
    rw [he6, List.length_take] at h1
    simp only [Slice.length] at hle
    simp only [List.length_nil] at h1
    omega
  exact ⟨he6, UScalar.eq_of_val_eq hlen⟩

/-- Unconditional RFC 1122 reassembly buffer payload capacity `556 ≤ data_max`
across the entire native `68..65535` range. -/
theorem IpNativeEvolvedInv.data_max_ge_556
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (h : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q) :
    556 ≤ s.reasm.data_max.val := by
  have := h.data_room_576; omega

/-- Lifting only `c.mtu` to `576#usize` when `c.mtu.val < 576` (so `e6.held = []`)
produces a `ConfigOk` witness with identical addresses, groups, hop limit,
timeout, and `any_ip` flags, enabling reuse of MTU-independent `IpLayer`
addressing lemmas without modifying `ConfigOk`. -/
theorem _root_.IpLayerTop.RoutedConfigOk.liftConfigOk_576
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    (h : RoutedConfigOk c e4 e6 g4 g6) (hlt : c.mtu.val < 576) :
    ConfigOk { c with mtu := 576#usize } e4 e6 g4 g6 where
  mtu_ge := by
    have he6 := h.e6_nil_of_lt_1280 (by omega)
    simp [he6]
  mtu_le := by show (576#usize : Usize).val ≤ 65535; decide
  hop_limit_pos := h.hop_limit_pos
  reassembly_timeout_pos := h.reassembly_timeout_pos
  addrs4_ok := h.addrs4_ok
  addrs6_ok := h.addrs6_ok
  groups4_ok := h.groups4_ok
  groups6_ok := fun g inside => by have := (h.groups6_ok g inside).2.2.2; omega

theorem hostOf_with_mtu_addressed4 (c : Config) (m : Usize) (e4 : List Cidr4) (e6 : Addresses6)
    (g4 : List U32) (g6 : List U128) (p : List UInt8) (lc : StackBoundary.LinkCast) :
    Addressed4 (hostOf { c with mtu := m } e4 e6 g4 g6) p lc ↔
      Addressed4 (hostOf c e4 e6 g4 g6) p lc := by
  rfl

/-! ## Section 2: Exact low-MTU `v6.report` -/

/-- Whenever `host.v6_len = 0#usize`, `v6.Host.own6` returns `ok false`. -/
theorem v6_own6_false_of_v6_len_zero
    {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s6 : Slice Cidr6) (d : U128)
    (has6 : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6 = ok s6)
    (hZero : host.v6_len = 0#usize) :
    v6.Host.own6 mem host d = ok false := by
  unfold v6.Host.own6
  rw [has6, bind_ok, hZero, v6.Host.own6_loop]
  rfl

/-- Whenever `host.v6_len = 0#usize` (automatic for all `mtu < 1280`, including
the entire `68..575` low-MTU range), `v6.report` always returns `ok host`
unchanged without queueing any ICMPv6 error or touching `host.limit`. -/
theorem v6_report_eq_host_of_v6_len_zero
    {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s6 : Slice Cidr6) (now : U64) (cast : fictionet_interface_packets.LinkCast)
    (invoking : Array (Slice U8) 3#usize) (rep : v6.Report6)
    (has6 : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6 = ok s6)
    (hZero : host.v6_len = 0#usize) :
    v6.report mem host now cast invoking rep = ok host := by
  unfold v6.report
  obtain ⟨s0, hs0, _⟩ := ok_of_spec (Array.index_usize_spec invoking 0#usize (by simp))
  refine low_refuse_bind hs0 ?_
  obtain ⟨ofix, hfix, _⟩ := ok_of_spec (Ipv6Write.ipv6_fixed_read Ipv6Walk.C s0)
  refine low_refuse_bind hfix ?_
  cases ofix with
  | none => rfl
  | some fixed =>
    dsimp only
    obtain ⟨b, hb, _⟩ := ok_of_spec (show v6.multicast fixed.source ⦃ _ => True ⦄ by
      unfold v6.multicast; step)
    refine low_refuse_bind hb ?_
    by_cases hsrc : (((fixed.source = 0#u128) || (fixed.source = 1#u128)) || b) = true
    · simp only [hsrc, ↓reduceIte]
    · simp only [hsrc, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨b1, hb1, _⟩ := ok_of_spec (show v6.multicast fixed.destination ⦃ _ => True ⦄ by
        unfold v6.multicast; step)
      refine low_refuse_bind hb1 ?_
      have hown := v6_own6_false_of_v6_len_zero mem host s6 fixed.destination has6 hZero
      cases cast <;> (
        dsimp only; split
        · rfl
        · refine low_refuse_bind hown ?_
          simp only [Bool.false_eq_true, ↓reduceIte, hZero]
          rfl)

end NativeArrivalLowMtuRefuse

#print axioms IpNativeEvolvedInv.e6_nil_and_v6_len_zero_of_lt_1280
#print axioms IpNativeEvolvedInv.data_max_ge_556
#print axioms hostOf_with_mtu_addressed4
#print axioms v6_own6_false_of_v6_len_zero
#print axioms v6_report_eq_host_of_v6_len_zero

end StackGlue.Poll
