import IpLayer.Effect.Initialization4
import IpLayer.Lemmas.Host.Arguments6
import IpLayer.Top.HeaderHop4
import IpLayer.Top.Inside.HeaderSource

/-! # What `Ip::header_inside` answers

A send that is not refused for its arguments asks what the host allows, and its length decides the answer. Its source is an
address of the host itself, but for an initializing host's broadcast. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpEffect

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {rq : fictionet_interface_datagrams.IpSend U32 Unit} {view : IpAdmissionView}

/-- The host sends `rq` from `source` to `destination`: from `0.0.0.0` to every host in address initialization, else from an address
it holds or takes in. -/
def SendsFrom4 (view : IpAdmissionView) (rq : fictionet_interface_datagrams.IpSend U32 Unit) (source destination : U32) : Prop :=
  source = 0#u32 ∧ rq.initializing = true ∧ rq.protocol = UDP ∧ destination = core.num.U32.MAX ∨
    source.val / 2 ^ 24 ≠ 0 ∧ view.sends4 source = true

/-- **`header_inside` of an IPv4 send** that it does not refuse for its arguments. -/
theorem IpAdmissionReads.header_inside4 (reads : IpAdmissionReads mem s.host view) {da : Std.Array U8 4#usize}
    (destination : rq.destination = .V4 da) {answer} (run : Ip.header_inside mem s rq = ok answer)
    (legal : answer ≠ .Never .Arguments) :
    let dst := core.num.U32.from_be_bytes da
    ∃ sa most, rq.source = .V4 sa ∧ rq.hop_limit.getD s.host.config.hop_limit ≠ 0#u8 ∧
      SendsFrom4 view rq (core.num.U32.from_be_bytes sa) dst ∧
      (Host.takes_local mem s.host rq.source = ok true ∨ dst = core.num.U32.MAX) ∧
      dst.val / 2 ^ 24 ≠ 0 ∧ dst.val / 2 ^ 24 ≠ 127 ∧
      InsideMost mem s rq.tos rq.destination most ∧ SizedAnswer rq most answer := by
  obtain ⟨most, inside, run⟩ := (header_inside_effect ..).mp run
  have tail (tail : Inside4 rq most (core.num.U32.from_be_bytes da) answer) :
      (core.num.U32.from_be_bytes da).val / 2 ^ 24 ≠ 0 ∧ (core.num.U32.from_be_bytes da).val / 2 ^ 24 ≠ 127 ∧
        SizedAnswer rq most answer := by
    cases tail with
    | badDestination => exact absurd rfl legal
    | routed first notZero notLoopback header =>
      rw [← top_octet4 first]
      exact ⟨fun h => notZero (UScalar.eq_of_val_eq h), fun h => notLoopback (UScalar.eq_of_val_eq h),
        header_to_sized header⟩
  cases run with
  | unspecified aim source nonzero _ _ asked route =>
    cases fictionet_core.addresses.Address.V4.inj (aim.symm.trans destination)
    obtain ⟨above, below, sized⟩ := tail route
    rw [initialization4_eq] at asked
    have asked := Library.ok_inj asked
    simp only [initializing4, Bool.and_eq_true, decide_eq_true_eq] at asked
    obtain ⟨⟨⟨booting, protocol⟩, zero⟩, all⟩ := asked
    exact ⟨_, most, source, nonzero, .inl ⟨zero, booting, protocol, all⟩, .inr all, above, below, inside, sized⟩
  | held aim source nonzero shifted assigned own route =>
    cases fictionet_core.addresses.Address.V4.inj (aim.symm.trans destination)
    obtain ⟨above, below, sized⟩ := tail route
    refine ⟨_, most, source, nonzero,
      .inr ⟨fun h => assigned (UScalar.eq_of_val_eq ((top_octet4 shifted).trans h)), ?_⟩, .inl own, above, below, inside, sized⟩
    rw [source] at own
    unfold IpAdmissionView.sends4
    rcases reads.takes_local4 own with holds | ⟨ours, narrow⟩
    · rw [Library.ok_inj ((reads.holds4_run _).symm.trans holds), Bool.true_or]
    · rw [Library.ok_inj ((reads.takes4_run _).symm.trans ours), Library.ok_inj ((reads.broadcast4_run _).symm.trans narrow)]
      exact Bool.or_true _
  | anyIp _ _ _ _ _ _ no => cases Library.ok_inj no
  | v6 aim | v6Refused aim => cases destination.symm.trans aim
  | mixed | zeroTtl | unspecifiedRefused | unowned => exact absurd rfl legal

/-- **`header_inside` of an IPv6 send** that it neither refuses for its arguments nor has wait. -/
theorem IpAdmissionReads.header_inside6 (reads : IpAdmissionReads mem s.host view) {da : Std.Array U8 16#usize}
    (destination : rq.destination = .V6 da) {answer} (run : Ip.header_inside mem s rq = ok answer)
    (legal : answer ≠ .Never .Arguments) (now : answer ≠ .Later) :
    ∃ sa most, Arguments6 s.host.config.loopback rq sa da ∧
      SendsFrom6 view rq (core.num.U128.from_be_bytes sa) (core.num.U128.from_be_bytes da) ∧
      Host.takes_local mem s.host rq.source = ok true ∧
      InsideMost mem s rq.tos rq.destination most ∧ SizedAnswer rq most answer := by
  obtain ⟨most, inside, run⟩ := (header_inside_effect ..).mp run
  cases run with
  | unspecified aim | held aim | anyIp aim => cases destination.symm.trans aim
  | mixed | zeroTtl | unspecifiedRefused | unowned => exact absurd rfl legal
  | v6 aim found made =>
    cases fictionet_core.addresses.Address.V6.inj (destination.symm.trans aim)
    cases found with
    | passed check own =>
      obtain ⟨sa, args, from_⟩ := reads.check6_arguments destination check
      exact ⟨sa, most, args, from_, own, inside, header_to_sized made⟩
  | v6Refused _ found =>
    cases found with
    | refused check => exact (check_send6_refuses check).elim (absurd · legal) (absurd · now)
    | foreign => exact absurd rfl legal

#print axioms IpAdmissionReads.header_inside4
#print axioms IpAdmissionReads.header_inside6

end IpLayerTop
