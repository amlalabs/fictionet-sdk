import IpLayer.Effect.Host.Route6For
import IpLayer.Top.Admission.Takes
import IpLayer.Top.Arguments6

/-! # A send that passes the checks of an IPv6 send has the arguments the host asks for -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpEffect

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {rq : fictionet_interface_datagrams.IpSend U32 Unit} {view : IpAdmissionView}

theorem arguments6_of_run {Pick : U128 → _ → Prop} {loopback : Bool} {da : Std.Array U8 16#usize}
    (destination : rq.destination = .V6 da) {hop : Option fictionet_core.addresses.Address}
    (run : Route6ForRun Pick loopback rq (core.num.U128.from_be_bytes da) (.Ok hop)) :
    ∃ sa, Arguments6 loopback rq sa da ∧ Pick (core.num.U128.from_be_bytes sa) (.Ok hop) := by
  set dst := core.num.U128.from_be_bytes da
  cases run with
  | checked source plain high16 high8 allowed first sourceAllowed pick =>
    rename_i sa low16 low8 _
    set src := core.num.U128.from_be_bytes sa
    unfold extensionProtocol6 at plain
    push Not at plain
    obtain ⟨p0, p43, p44, p46, p50, p51, p59, p60⟩ := plain
    have shift {x r : U128} {n : I32} (run : x >>> n = ok r) (small : 0 ≤ n.val ∧ n.val < 128) :
        r.val = x.val / 2 ^ n.toNat := by
      obtain ⟨_, again, value, _⟩ := Library.ok_of_spec (U128.ShiftRight_IScalar_spec x n small.1 (by simpa using small.2))
      rw [Library.ok_inj (run.symm.trans again), value, Nat.shiftRight_eq_div_pow]
    have top := shift high8 (by decide)
    have first := shift first (by decide)
    have low : (UScalar.cast .U8 low16 &&& 15#u8).val = (dst.val / 2 ^ 112) % 16 := by
      simp only [UScalar.val_and, UScalar.cast_val_eq, shift high16 (by decide)]
      rw [show (15#u8 : U8).val = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      change (dst.val / 2 ^ 112 % 256) % 16 = _
      omega
    refine ⟨sa, ⟨source, destination, p0, p43, p44, p46, p50, p51, p59, p60, fun h => allowed ?_, fun h => allowed ?_,
      fun ⟨group, narrow⟩ => allowed ?_, fun h => sourceAllowed ?_, fun h => sourceAllowed ?_⟩, pick⟩
    · simp [destinationRefused6, show dst = 0#u128 from UScalar.eq_of_val_eq (by rw [h]; rfl)]
    · simp [destinationRefused6, show dst = 1#u128 from UScalar.eq_of_val_eq (by rw [h]; rfl)]
    · have group : low8 = 255#u128 := UScalar.eq_of_val_eq (top.trans group)
      rcases narrow with zero | ⟨one, off⟩
      · simp [destinationRefused6, group, show UScalar.cast .U8 low16 &&& 15#u8 = 0#u8 from
          UScalar.eq_of_val_eq (by rw [low, zero]; rfl)]
      · simp [destinationRefused6, group, off, show UScalar.cast .U8 low16 &&& 15#u8 = 1#u8 from
          UScalar.eq_of_val_eq (by rw [low, one]; rfl)]
    · simp [sourceRefused6, show src = 1#u128 from UScalar.eq_of_val_eq (by rw [h]; rfl)]
    · simp [sourceRefused6, show _ = 255#u128 from UScalar.eq_of_val_eq (first.trans h)]

/-- **An IPv6 send that gets a route** asks what the host allows. When the last-route cache answers, it names the source. -/
theorem IpAdmissionReads.route6_arguments (reads : IpAdmissionReads mem host view) {da : Std.Array U8 16#usize}
    (destination : rq.destination = .V6 da) {hop : Option fictionet_core.addresses.Address}
    (run : Host.route6_for mem host rq (core.num.U128.from_be_bytes da) = ok (.Ok hop)) :
    ∃ sa, Arguments6 host.config.loopback rq sa da ∧
      let source := core.num.U128.from_be_bytes sa
      (SendsFrom6 view rq source (core.num.U128.from_be_bytes da) ∨
        source ≠ 0#u128 ∧ ∃ next, host.last6 = (source, core.num.U128.from_be_bytes da, some next)) := by
  obtain ⟨sa, args, pick⟩ := arguments6_of_run destination ((route6_for_effect ..).mp run)
  refine ⟨sa, args, ?_⟩
  cases pick with
  | unspecified zero asked => exact .inl (.inl ⟨zero, asked⟩)
  | cached set hit => exact .inr ⟨set, _, (cachedHop6_hit hit).1⟩
  | lookup set _ found =>
    refine .inl (.inr ⟨set, ?_⟩)
    rw [IpAdmissionView.sends6_eq]
    cases found with
    | held holds => rw [Library.ok_inj ((reads.holds6_run _).symm.trans holds), Bool.true_or]
    | anyIp _ ours => rw [Library.ok_inj ((reads.takes6_run _).symm.trans ours), Bool.or_true]

/-- A send that passes the check alone asks what the host allows. -/
theorem IpAdmissionReads.check6_arguments (reads : IpAdmissionReads mem host view) {da : Std.Array U8 16#usize}
    (destination : rq.destination = .V6 da) {hop : Option fictionet_core.addresses.Address}
    (run : Host.check_send6 mem host rq (core.num.U128.from_be_bytes da) false = ok (.Ok hop)) :
    ∃ sa, Arguments6 host.config.loopback rq sa da ∧
      SendsFrom6 view rq (core.num.U128.from_be_bytes sa) (core.num.U128.from_be_bytes da) := by
  obtain ⟨sa, args, pick⟩ := arguments6_of_run destination ((check_send6_effect ..).mp run)
  refine ⟨sa, args, ?_⟩
  cases pick with
  | unspecified zero asked => exact .inl ⟨zero, asked⟩
  | cached _ no => cases no
  | sender set _ sender =>
    refine .inr ⟨set, ?_⟩
    rw [IpAdmissionView.sends6_eq]
    cases sender with
    | held holds => rw [Library.ok_inj ((reads.holds6_run _).symm.trans holds), Bool.true_or]
    | anyIp _ ours => rw [Library.ok_inj ((reads.takes6_run _).symm.trans ours), Bool.or_true]

end IpLayerTop
